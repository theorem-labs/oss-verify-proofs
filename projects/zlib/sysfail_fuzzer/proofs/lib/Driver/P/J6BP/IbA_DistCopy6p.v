(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface InflateState InflateArms InfBack.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.J6P Require Import InflRod6p.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.J6BP Require Import IbCtx6p IbLib6p IbMem6p IbA_DistSp IbA_DistCopy0p IbA_DistCopy1p IbA_DistCopy2p IbA_DistCopy4p IbA_DistCopy5p.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.
Section Go.
  Variable v : ibcv.
  Hypothesis C : ibctx v.

  

  Definition IBFIXM (R : bvmap 5 word) : Prop :=
    getr R 2 = zw (bc_sp v - IB_FRAME) /\ getr R 19 = zw (bc_S v) /\ getr R 23 = zw AddrPS.f_ib_in
    /\ getr R 24 = zw (bc_S v + 168) /\ getr R 9 = zw AddrPS.f_ib_out
    /\ getr R 3 = getr (bc_R0 v) 3 /\ getr R 4 = getr (bc_R0 v) 4.
  Lemma IBFIX_M : forall R, IBFIX v R -> IBFIXM R.
  Proof. intros R (F2 & F19 & F23 & F27 & F24 & F9 & F3 & F4). unfold IBFIXM. auto 8. Qed.
  Lemma IBFIXM_fix : forall R, IBFIXM R -> getr R 27 = zw (bc_ZP v) -> IBFIX v R.
  Proof. intros R (F2 & F19 & F23 & F24 & F9 & F3 & F4) F27. unfold IBFIX. auto 9. Qed.

  Lemma dc_go : forall (b : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte) (from cp dp dn : Z),
    IBMEM v b I0 M -> IBFIXM R ->
    getr R 18 = zw (ir_hold (w_r (b_w b))) -> getr R 22 = zw (ir_bits (w_r (b_w b))) ->
    getr R 21 = zw (ir_have (w_r (b_w b))) ->
    getr R 10 = zw (dp - dn) -> getr R 11 = zw cp -> getr R 12 = zw (bc_W v + ir_put (w_r (b_w b)) + cp) ->
    getr R 26 = zw (bc_W v + ir_put (w_r (b_w b))) -> getr R 27 = zw (ir_left (w_r (b_w b))) ->
    0 <= dp < 2 ^ 31 -> 0 <= dn < 2 ^ 31 -> from = ir_put (w_r (b_w b)) + (dp - dn) ->
    1 <= cp <= ir_left (w_r (b_w b)) -> ir_left (w_r (b_w b)) < 2 ^ 31 -> 0 <= ir_put (w_r (b_w b)) -> 0 <= from ->
    ir_put (w_r (b_w b)) + cp <= bc_WN v -> from + cp <= bc_WN v ->
    is_mode (w_s (b_w b)) = LEN -> 0 <= is_length (w_s (b_w b)) - cp < 2 ^ 31 ->
    arr_len (is_window (w_s (b_w b))) = bc_WN v ->
    (forall i, 0 <= i < bc_WN v -> 0 <= arr_get (is_window (w_s (b_w b))) i < 256) ->
    cell DPSImg.psegsS M (bc_S v + 108) 4 (is_length (w_s (b_w b)) - cp) ->
    cell DPSImg.psegsS M (bc_S v + 112) 4 (is_offset (w_s (b_w b))) ->
    cell DPSImg.psegsS M (bc_sp v - IB_FRAME + 8) 8 (bc_ZP v) ->
    exists R' M' pc', msteps DPSImg.psegsS (mkst R (zw dc_L) M s6p_rom) (mkst R' (zw pc') M' s6p_rom)
      /\ ib_mframe v M M' /\ IBMEM v (bset_w b (mct_w (b_w b) from cp)) I0 M' /\ IBFIXM R'
      /\ IBVARS v (mct_w (b_w b) from cp) R'
      /\ cell DPSImg.psegsS M' (bc_S v + 108) 4 (is_length (w_s (b_w b)) - cp)
      /\ cell DPSImg.psegsS M' (bc_S v + 112) 4 (is_offset (w_s (b_w b)))
      /\ cell DPSImg.psegsS M' (bc_sp v - IB_FRAME + 8) 8 (bc_ZP v)
      /\ (is_length (w_s (b_w b)) - cp <> 0 -> pc' = dc_T)
      /\ (is_length (w_s (b_w b)) - cp = 0 -> pc' = pcb_disp /\ getr R' 10 = zw LEN /\ IBFIX v R').
  Proof.
    intros b I0 R M from cp dp dn HM HF G18 G21 G20 G10 G11 G12 G27 G24 Hdp Hdn Ef Hc HL Hp Hf Hpc Hfc Hm Hl Hwl Hwb
      C92 C96 C8.
    pose proof C as C'.
    destruct C' as [_ Csp CZ CS _ CW _ _ _ DfW _ _ _ _ DSW _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _].
    destruct Csp as (Csp1 & Csp2 & Csp3 & Csp4). destruct CZ as (CZ1 & CZ2 & CZ3).
    destruct CS as (CS1 & CS2 & CS3). destruct CW as (CW1 & CW2 & CW3).
    pose proof HF as (F2 & F26 & F22 & F23 & F24 & F3 & F4).
    unfold IB_FRAME in *.
     
    destruct (dc_bytes v C (Z.to_nat cp) b I0 R M from (ir_put (w_r (b_w b))) dp dn HM ltac:(lia) G10
                ltac:(rewrite Z2Nat.id by lia; exact G12) G27 Hdp Hdn Ef Hp Hf
                ltac:(rewrite Z2Nat.id by lia; exact Hpc) ltac:(rewrite Z2Nat.id by lia; exact Hfc) Hwl Hwb)
      as (R1 & M1 & MS1 & AO1 & MG1 & HM1 & R1_27 & FR1).
    rewrite Z2Nat.id in AO1, R1_27 by lia.
    assert (HMt : IBMEM v (bset_w b (mct_w (b_w b) from cp)) I0 M1).
    { apply (ibmem_same v _ I0 M1 (mct_w (b_w b) from cp) HM1); try reflexivity; repeat split; reflexivity. }
    assert (Dj : forall a n, bc_S v <= a -> a + n <= bc_S v + 7176 ->
                 disj_franges [(bc_W v + ir_put (w_r (b_w b)), cp)] a n).
    { intros a n H1 H2 x Hx Hin. cbn [in_franges] in Hin. lia. }
    assert (C92' : cell DPSImg.psegsS M1 (bc_S v + 108) 4 (is_length (w_s (b_w b)) - cp))
      by (eapply cell_agree_out; [exact AO1 | apply Dj; cbn; lia | lia | cbn; lia | exact C92]).
    assert (C96' : cell DPSImg.psegsS M1 (bc_S v + 112) 4 (is_offset (w_s (b_w b))))
      by (eapply cell_agree_out; [exact AO1 | apply Dj; cbn; lia | lia | cbn; lia | exact C96]).
    assert (C8' : cell DPSImg.psegsS M1 (bc_sp v - 240 + 8) 8 (bc_ZP v)).
    { eapply cell_agree_out; [exact AO1 | | lia | cbn; lia | exact C8].
      intros x Hx Hin. cbn [in_franges] in Hin. cbn in Hx. lia. }
    assert (MF1 : ib_mframe v M M1).
    { split; [exact MG1|]. intros x X1 X2 X3 X4 X5. apply AO1. cbn [in_franges]. lia. }
    assert (HF1 : IBFIXM R1) by (unfold IBFIXM, IB_FRAME; rewrite !FR1 by reflexivity; exact HF).
    assert (R1_24 : getr R1 27 = zw (ir_left (w_r (b_w b)))) by (rewrite FR1 by reflexivity; exact G24).
    assert (R1_11 : getr R1 11 = zw cp) by (rewrite FR1 by reflexivity; exact G11).
    destruct (Z.eq_dec (is_length (w_s (b_w b)) - cp) 0) as [Z0|NZ].
    -  
      pose proof HMt as HMt'. destruct HMt' as [_ Mmode _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _].
      destruct (dc_end_done M1 R1 (bc_sp v - 240) (bc_S v) (bc_ZP v) (ir_left (w_r (b_w b))) cp LEN
                  ltac:(rewrite FR1 by reflexivity; exact F2)
                  ltac:(rewrite FR1 by reflexivity; exact F26) R1_24 R1_11 ltac:(lia)
                  ltac:(rewrite Zminus_mod, Csp3; reflexivity) ltac:(lia) CS1 CS2 CS3 ltac:(lia) HL
                  ltac:(unfold LEN; lia) ltac:(rewrite <- Z0; exact C92') ltac:(rewrite <- Hm; exact Mmode) C8')
        as (R2 & MS2 & R2_10 & R2_19 & R2_24 & FR2).
      assert (HF2 : IBFIXM R2) by (unfold IBFIXM, IB_FRAME; rewrite !FR2 by reflexivity; exact HF1).
      exists R2, M1, pcb_disp. split; [exact (msteps_trans DPSImg.psegsS _ _ _ MS1 MS2)|].
      split; [exact MF1|]. split; [exact HMt|]. split; [exact HF2|].
      split.
      { unfold IBVARS, mct_w. cbv zeta. cbn [w_r irset_left irset_put ir_hold ir_bits ir_have ir_put ir_left].
        rewrite !FR2 by reflexivity. rewrite !FR1 by reflexivity.
        split; [exact G18|]. split; [exact G21|]. split; [exact G20|].
        split; [rewrite R1_27; f_equal; lia | exact R2_19]. }
      split; [exact C92'|]. split; [exact C96'|]. split; [exact C8'|].
      split; [intros E; contradiction | intros _; split; [reflexivity|]; split; [exact R2_10|]].
      exact (IBFIXM_fix R2 HF2 R2_24).
    -  
      destruct (dc_end_more M1 R1 (bc_S v) (ir_left (w_r (b_w b))) cp (is_length (w_s (b_w b)) - cp)
                  ltac:(rewrite FR1 by reflexivity; exact F26) R1_24 R1_11 CS1 CS2 CS3 ltac:(lia) HL ltac:(lia) C92')
        as (R2 & MS2 & R2_19 & FR2).
      exists R2, M1, dc_T. split; [exact (msteps_trans DPSImg.psegsS _ _ _ MS1 MS2)|].
      split; [exact MF1|]. split; [exact HMt|].
      split; [unfold IBFIXM, IB_FRAME; rewrite !FR2 by reflexivity; exact HF1|].
      split.
      { unfold IBVARS, mct_w. cbv zeta. cbn [w_r irset_left irset_put ir_hold ir_bits ir_have ir_put ir_left].
        rewrite !FR2 by reflexivity. rewrite !FR1 by reflexivity.
        split; [exact G18|]. split; [exact G21|]. split; [exact G20|].
        split; [rewrite R1_27; f_equal; lia | exact R2_19]. }
      split; [exact C92'|]. split; [exact C96'|]. split; [exact C8'|].
      split; [intros _; reflexivity | intros E; contradiction].
  Qed.
End Go.
End FXG.
