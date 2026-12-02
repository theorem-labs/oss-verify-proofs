(* unit-d (ZIB_P DIST,           ): the P twin of           's               on the plain dsl build: the length's
   NEEDBITS(extra) loop (from IbA_Dist1p.dx_L, the have test, +0xb28) over g-residue's J6BP relation: the model's
   NEEDBITS_k against the machine; enough bits end at the add (dx_A, +0xbc0: a0 = extra, s0 = length from state + 92),
   a dry input at in()'s entry (ra = dx_R). P keeps extra in a0 through the loop (no reload but after in()), and the
   loop leaves s8 alone, so IBFIX (s8 = 24) holds throughout. NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InfBack.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflRod6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP Require Import IbCtx6p IbLib6p IbPull6p IbA_LenSym3p IbA_Dist1p.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.
Section Loops.
  Variable v : ibcv.
  Hypothesis C : ibctx v.

  (* zlib 1.4 (                 , STATEMENT EDIT, IbA_Dist1p's 1.4 code facts): in()'s descriptor is not in a
     register (premise and conclusion `x25 = descriptor` gone; dx_call reads FR + 120); the exit to the add has
     a1 = -1 (inflateBack + 0xb58); put is in x26 and left in x20 *)
  Lemma dx_loop : forall (k : nat) (b : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte) (ex len : Z),
    IBMEM v b I0 M -> IBFIX v R -> IBVARS v (b_w b) R -> getr R 10 = zw ex ->
    cell DPImg.psegs M (bc_S v + 108) 4 len -> 0 <= ex <= 15 -> 0 <= len < 2 ^ 16 ->
    0 <= ir_bits (w_r (b_w b)) < ex -> 0 <= ir_hold (w_r (b_w b)) < 2 ^ ir_bits (w_r (b_w b)) ->
    (forall j, 0 <= j < ir_have (w_r (b_w b)) ->
               0 <= arr_get (ic_input (w_c (b_w b))) (ir_next (w_r (b_w b)) + j) < 256) ->
    ex <= ir_bits (w_r (b_w b)) + 8 * Z.of_nat k ->
    match NEEDBITS_k k ex (b_w b) with
    | ARun _ w1 => exists R1 M1,
        msteps DPImg.psegs (mkst R (zw dx_L) M s6p_rom) (mkst R1 (zw dx_A) M1 s6p_rom)
        /\ ib_mframe v M M1 /\ IBMEM v (bset_w b w1) I0 M1 /\ IBFIX v R1 /\ IBVARS v w1 R1
        /\ getr R1 10 = zw ex /\ getr R1 8 = zw len /\ getr R1 11 = zw (-1)
        /\ cell DPImg.psegs M1 (bc_S v + 108) 4 len
        /\ w_s w1 = w_s (b_w b) /\ w_c w1 = w_c (b_w b)
        /\ ir_put (w_r w1) = ir_put (w_r (b_w b)) /\ ir_left (w_r w1) = ir_left (w_r (b_w b))
        /\ 0 <= ir_hold (w_r w1) < 2 ^ ir_bits (w_r w1) /\ ex <= ir_bits (w_r w1) < ex + 8
        /\ (forall j, 0 <= j < ir_have (w_r w1) -> 0 <= arr_get (ic_input (w_c w1)) (ir_next (w_r w1) + j) < 256)
        /\ agree_out [(bc_sp v - IB_FRAME + 128, 8)] M M1
    | ALeave w1 => exists R1 M1,
        msteps DPImg.psegs (mkst R (zw dx_L) M s6p_rom) (mkst R1 (zw AddrP.f_ib_in) M1 s6p_rom)
        /\ ib_mframe v M M1 /\ IBMEM v (bset_w b w1) I0 M1 /\ IBFIX v R1 /\ ir_have (w_r w1) = 0
        /\ getr R1 26 = zw (bc_W v + ir_put (w_r w1)) /\ getr R1 20 = zw (ir_left (w_r w1))
        /\ getr R1 10 = zw (bc_CP v) /\ getr R1 11 = zw (bc_sp v - IB_FRAME + 128) /\ getr R1 1 = zw dx_R
    | ARet _ _ => False
    end.
  Proof.
    induction k as [|k IH]; intros b I0 R M ex len HM HF HV G10 Clen Hex Hlen Hb Hh Hin Hk;
      [exfalso; cbn [Z.of_nat] in Hk; lia|].
    pose proof C as C'.
    destruct C' as [Cret Csp CZ CS CC CW DfZ DfS DfC DfW DZS DZC DZW DSC DSW DCW CI DIf DIZ DIS DIC DIW OZ OC OS OW
                    NI DNf DNZ DNS DNC DNW Sb].
    destruct Csp as (Csp1 & Csp2 & Csp3 & Csp4). destruct CS as (CS1 & CS2 & CS3).
    destruct CC as (CC1 & CC2 & CC3). destruct CI as (CI1 & CI2 & CI3). destruct NI as (NI1 & NI2 & NI3 & NI4).
    clear Cret DfZ DfC DfW DZS DZC DZW DSC DSW DCW DIZ DIC DIW OZ OC OS OW DNZ DNC DNW CZ CW.
    pose proof HM as HM'.
    destruct HM' as [_ _ _ _ _ _ _ Min Mnx (Hv0 & Hv1) _ _ _ _ Mfr MmF _ _ _ _ _].
    destruct Mfr as (_ & F120 & _).
    pose proof HF as (F2 & F26 & F22 & F9 & F23 & F24 & F3 & F4).
    pose proof HV as (V18 & V21 & V20 & V27 & V19).
    unfold IB_FRAME in *.
    destruct (Z.eq_dec (ir_have (w_r (b_w b))) 0) as [H0|H1].
    - (* no input: up to in() *)
      rewrite (needbits_k_leave k ex (b_w b) ltac:(lia) H0). rewrite H0 in V20.
      destruct (dx_call M R (bc_sp v - 240) (bc_CP v) F2 V20 F22 ltac:(lia)
                  ltac:(rewrite Zminus_mod, Csp3; reflexivity) ltac:(lia) F120)
        as (R1 & MS & R1_10 & R1_11 & R1_1 & FR1).
      exists R1, M. split; [exact MS|]. split; [apply ib_mframe_refl|].
      split; [destruct b; exact HM|]. split; [unfold IBFIX; rewrite !FR1 by reflexivity; exact HF|].
      split; [exact H0|]. rewrite !FR1 by reflexivity.
      split; [exact V27|]. split; [exact V19|]. split; [exact R1_10|]. split; [exact R1_11 | exact R1_1].
    - (* one byte off next *)
      rewrite (needbits_k_pull k ex (b_w b) ltac:(lia) H1).
      destruct Hv1 as [Hv1|Hv1]; [contradiction|].
      assert (Hh31 : ir_have (w_r (b_w b)) < 2 ^ 31) by (clear - Hv1 CI3 NI3; lia).
      assert (Hnx : 1 <= I0 + ir_next (w_r (b_w b)) < 2 ^ 63 - 1) by (clear - Hv1 Hv0 H1 NI1 NI2 NI4 CI1 CI2; lia).
      assert (HnF : I0 + ir_next (w_r (b_w b)) + 1 <= bc_sp v - 240 + 128
                    \/ bc_sp v - 240 + 136 <= I0 + ir_next (w_r (b_w b))) by (clear - Hv1 Hv0 H1 DIf DNf; lia).
      pose proof (Min 0 ltac:(lia)) as Cby. cbv beta in Cby. rewrite Z.mul_0_r, !Z.add_0_r in Cby.
      pose proof (Hin 0 ltac:(lia)) as Hby. rewrite Z.add_0_r in Hby.
      pose proof (ibmem_pull1 v C b I0 M HM ltac:(lia)) as HM1. unfold IB_FRAME in HM1.
      assert (Ph : ir_hold (w_r (pull1 (b_w b)))
                   = ir_hold (w_r (b_w b)) + arr_get (ic_input (w_c (b_w b))) (ir_next (w_r (b_w b)))
                                             * 2 ^ ir_bits (w_r (b_w b))) by (apply pull1_hold40; lia).
      assert (Pb : ir_bits (w_r (pull1 (b_w b))) = ir_bits (w_r (b_w b)) + 8)
        by (unfold pull1; cbn [w_r wset_r ir_bits]; apply wrap32_id; lia).
      assert (Pv : ir_have (w_r (pull1 (b_w b))) = ir_have (w_r (b_w b)) - 1)
        by (unfold pull1; cbn [w_r wset_r ir_have]; apply wrap32_id; lia).
      assert (Pin : forall j, 0 <= j < ir_have (w_r (pull1 (b_w b))) ->
                    0 <= arr_get (ic_input (w_c (pull1 (b_w b)))) (ir_next (w_r (pull1 (b_w b))) + j) < 256).
      { intros j Hj. rewrite Pv in Hj. unfold pull1. cbn [w_c w_r wset_r ir_next].
        replace (ir_next (w_r (b_w b)) + 1 + j) with (ir_next (w_r (b_w b)) + (1 + j)) by lia. apply Hin. lia. }
      assert (Ph2 : 0 <= ir_hold (w_r (pull1 (b_w b))) < 2 ^ ir_bits (w_r (pull1 (b_w b)))).
      { rewrite Ph, Pb. apply pull1_lt40; lia. }
      assert (MFw : ib_mframe v M (wbytes M (zw (bc_sp v - 240 + 128))
                                     (Z_to_le_bytes 8 (I0 + ir_next (w_r (b_w b)) + 1))))
        by (apply ib_mframe_w; unfold IB_FRAME; rewrite ?length_Z_to_le_bytes; lia).
      assert (Clen1 : cell DPImg.psegs (wbytes M (zw (bc_sp v - 240 + 128))
                                          (Z_to_le_bytes 8 (I0 + ir_next (w_r (b_w b)) + 1)))
                        (bc_S v + 108) 4 len)
        by (apply cell_write_other; [exact Clen | ..]; rewrite ?length_Z_to_le_bytes; clear - Sb CS1 CS2 Csp1 Csp2; lia).
      assert (HV1 : forall R1, getr R1 18 = zw (ir_hold (w_r (b_w b)) + arr_get (ic_input (w_c (b_w b)))
                                                 (ir_next (w_r (b_w b))) * 2 ^ ir_bits (w_r (b_w b))) ->
                     getr R1 22 = zw (ir_bits (w_r (b_w b)) + 8) -> getr R1 21 = zw (ir_have (w_r (b_w b)) - 1) ->
                     getr R1 26 = getr R 26 -> getr R1 20 = getr R 20 -> IBVARS v (pull1 (b_w b)) R1)
        by (intros R1 Q18 Q21 Q20 Q27 Q19; unfold IBVARS; cbv zeta; rewrite Ph, Pb, Pv;
            split; [exact Q18|]; split; [exact Q21|]; split; [exact Q20|]; rewrite Q27, Q19;
            split; [exact V27 | exact V19]).
      destruct (Z_lt_le_dec (ir_bits (w_r (b_w b)) + 8) ex) as [Lt|Le].
      + (* back to the have test *)
        destruct (dx_pull_loop M R (bc_sp v - 240) (ir_hold (w_r (b_w b))) (ir_bits (w_r (b_w b)))
                    (ir_have (w_r (b_w b))) (I0 + ir_next (w_r (b_w b)))
                    (arr_get (ic_input (w_c (b_w b))) (ir_next (w_r (b_w b)))) ex
                    F2 V18 V21 V20 G10 ltac:(lia) ltac:(rewrite Zminus_mod, Csp3; reflexivity) Hh
                    ltac:(lia) ltac:(lia) Hnx Hby Hex Lt HnF Mnx Cby ltac:(intros x Hx; apply MmF; lia))
          as (R1 & MS1 & R1_18 & R1_21 & R1_20 & FR1).
        assert (HF1 : IBFIX v R1) by (unfold IBFIX; rewrite !FR1 by reflexivity; exact HF).
        assert (HV1' : IBVARS v (pull1 (b_w b)) R1)
          by (apply HV1; [exact R1_18 | exact R1_21 | exact R1_20 | apply FR1; reflexivity | apply FR1; reflexivity]).
        specialize (IH (bset_w b (pull1 (b_w b))) I0 R1 _ ex len HM1 HF1 HV1'
                      ltac:(rewrite FR1 by reflexivity; exact G10)
                      Clen1 Hex Hlen ltac:(cbn [b_w bset_w]; rewrite Pb; lia) Ph2 Pin
                      ltac:(cbn [b_w bset_w]; rewrite Pb; cbn [Z.of_nat] in Hk |- *; lia)).
        change (b_w (bset_w b (pull1 (b_w b)))) with (pull1 (b_w b)) in IH.
        destruct (NEEDBITS_k k ex (pull1 (b_w b))) as [[] w2 | w2 | rc w2]; [| | exact IH].
        * destruct IH as (R2 & M2 & MS2 & MF2 & HM2 & HF2 & HV2 & Q10 & Q8 & Q25 & Qc & Es & Ec & Ep & El
                          & Hh2 & Hb2 & Hin2 & Ag2).
          exists R2, M2. split; [exact (msteps_trans DPImg.psegs _ _ _ MS1 MS2)|].
          split; [eapply ib_mframe_trans; [exact MFw | exact MF2]|].
          split; [exact HM2|]. split; [exact HF2|]. split; [exact HV2|]. split; [exact Q10|]. split; [exact Q8|].
          split; [exact Q25|]. split; [exact Qc|].
          split; [exact Es|]. split; [exact Ec|]. split; [exact Ep|]. split; [exact El|]. split; [exact Hh2|].
          split; [exact Hb2|]. split; [exact Hin2|].
          eapply agree_out_trans; [| exact Ag2]; apply agree_out_wbytes; [apply agree_out_refl | lia | rewrite length_Z_to_le_bytes; lia | rewrite length_Z_to_le_bytes; intros ?x ?Hx; cbn [in_franges]; lia].
        * destruct IH as (R2 & M2 & MS2 & MF2 & HM2 & HF2 & Hz2 & Q27 & Q19 & Q10 & Q11 & Q1).
          exists R2, M2. split; [exact (msteps_trans DPImg.psegs _ _ _ MS1 MS2)|].
          split; [eapply ib_mframe_trans; [exact MFw | exact MF2]|].
          split; [exact HM2|]. split; [exact HF2|]. split; [exact Hz2|]. split; [exact Q27|].
          split; [exact Q19|]. split; [exact Q10|]. split; [exact Q11 | exact Q1].
      + (* the last byte: to the add *)
        rewrite (needbits_k_done k ex (pull1 (b_w b)) ltac:(lia)).
        destruct (dx_pull_exit M R (bc_sp v - 240) (bc_S v) (ir_hold (w_r (b_w b))) (ir_bits (w_r (b_w b)))
                    (ir_have (w_r (b_w b))) (I0 + ir_next (w_r (b_w b)))
                    (arr_get (ic_input (w_c (b_w b))) (ir_next (w_r (b_w b)))) ex len
                    F2 F26 V18 V21 V20 G10 ltac:(lia) ltac:(rewrite Zminus_mod, Csp3; reflexivity) CS1 CS2 CS3 Hh
                    ltac:(lia) ltac:(lia) Hnx Hby Hex Le Hlen ltac:(clear - Sb; lia) HnF Clen Mnx Cby
                    ltac:(intros x Hx; apply MmF; lia))
          as (R1 & MS1 & R1_18 & R1_21 & R1_20 & R1_8 & R1_11 & FR1).
        exists R1, (wbytes M (zw (bc_sp v - 240 + 128)) (Z_to_le_bytes 8 (I0 + ir_next (w_r (b_w b)) + 1))).
        split; [exact MS1|]. split; [exact MFw|].
        split; [exact HM1|]. split; [unfold IBFIX; rewrite !FR1 by reflexivity; exact HF|].
        split; [apply HV1; [exact R1_18 | exact R1_21 | exact R1_20 | apply FR1; reflexivity | apply FR1; reflexivity]|].
        split; [rewrite FR1 by reflexivity; exact G10|]. split; [exact R1_8|].
        split; [exact R1_11|]. split; [exact Clen1|].
        split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
        split; [exact Ph2|]. split; [rewrite Pb; lia|]. split; [exact Pin|]. apply agree_out_wbytes; [apply agree_out_refl | lia | rewrite length_Z_to_le_bytes; lia | rewrite length_Z_to_le_bytes; intros ?x ?Hx; cbn [in_franges]; lia].
  Qed.
End Loops.
End FXG.
