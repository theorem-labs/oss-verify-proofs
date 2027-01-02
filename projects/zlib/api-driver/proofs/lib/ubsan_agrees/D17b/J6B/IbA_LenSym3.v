(* E24b, IbA_LenSym3 (          ): the length code's first-level decode loop over        's relation. From the loop's
   head (ls_H), the model's DECODE_k against the machine, by the trips left: a hit ends at here (ls_B), a dry input
   at in()'s entry (ra = ls_R). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InfBack InflateGarbBase
  InflateInv InflateInvTab.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U Require Import Segs6u.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U Require Import InflRod6.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6B Require Import IbCtx6 IbLib6 IbPull6 IbA_LenSym0 IbA_LenSym1 IbA_LenTab.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

(* pull1's hold, for bits <= 40 *)
Lemma pull1_hold40 : forall w, 0 <= ir_hold (w_r w) < 2 ^ ir_bits (w_r w) -> 0 <= ir_bits (w_r w) <= 40 ->
  0 <= arr_get (ic_input (w_c w)) (ir_next (w_r w)) < 256 ->
  ir_hold (w_r (pull1 w)) = ir_hold (w_r w) + arr_get (ic_input (w_c w)) (ir_next (w_r w)) * 2 ^ ir_bits (w_r w).
Proof.
  intros w Hh Hb Hby. unfold pull1. cbn [w_r wset_r ir_hold]. unfold shl64. rewrite Z.shiftl_mul_pow2 by lia.
  assert (P : 2 ^ ir_bits (w_r w) <= 2 ^ 40) by (apply Z.pow_le_mono_r; lia).
  rewrite (wrap64_id (_ * _)) by nia. apply wrap64_id. nia.
Qed.

Lemma pull1_lt40 : forall h bi y, 0 <= h < 2 ^ bi -> 0 <= bi -> 0 <= y < 256 -> 0 <= h + y * 2 ^ bi < 2 ^ (bi + 8).
Proof.
  intros h bi y Hh Hb Hby. rewrite Z.pow_add_r by lia. change (2 ^ 8) with 256.
  assert (0 < 2 ^ bi) by (apply Z.pow_pos_nonneg; lia). nia.
Qed.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec.FPState}.
Section Loop1.
  Variable v : ibcv.
  Hypothesis C : ibctx v.

  Lemma ls_loop1 : forall (k : nat) (b : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte) (ext : Z),
    IBMEM v b I0 M -> IBFIX v R -> IBVARS v (b_w b) R ->
    getr R 18 = zw (ir_bits (w_r (b_w b))) -> getr R 12 = zw (is_lenbits (w_s (b_w b))) ->
    is_mode (w_s (b_w b)) = LEN ->
    tab_ok LENS (cat (is_codes (w_s (b_w b))) (is_lencode (w_s (b_w b)))) (is_lenbits (w_s (b_w b))) ext = true ->
    ext <= cext (is_lencode (w_s (b_w b))) -> ib_cofs (is_lencode (w_s (b_w b))) ->
    0 <= ir_hold (w_r (b_w b)) < 2 ^ ir_bits (w_r (b_w b)) -> 0 <= ir_bits (w_r (b_w b)) < 64 ->
    (forall j, 0 <= j < ir_have (w_r (b_w b)) ->
               0 <= arr_get (ic_input (w_c (b_w b))) (ir_next (w_r (b_w b)) + j) < 256) ->
    15 < ir_bits (w_r (b_w b)) + 8 * Z.of_nat k ->
    match DECODE_k k (is_lencode (w_s (b_w b))) (fun h => BITSv h (is_lenbits (w_s (b_w b)))) code_bits (b_w b) with
    | ARun h1 w1 => exists R1 M1,
        msteps s6u_segs (mkst R (zw ls_H) M s6u_rom) (mkst R1 (zw ls_B) M1 s6u_rom)
        /\ ib_mframe v M M1 /\ IBMEM v (bset_w b w1) I0 M1 /\ IBFIX v R1 /\ IBVARS v w1 R1
        /\ getr R1 18 = zw (ir_bits (w_r w1)) /\ getr R1 11 = zw (ib_codeptr v (is_lencode (w_s (b_w b))))
        /\ getr R1 12 = zw h1 /\ getr R1 26 = zw (h1 / 2 ^ 8) /\ getr R1 27 = zw (code_bits h1) /\ getr R1 14 = zw 1
        /\ w_s w1 = w_s (b_w b) /\ w_c w1 = w_c (b_w b)
        /\ ir_put (w_r w1) = ir_put (w_r (b_w b)) /\ ir_left (w_r w1) = ir_left (w_r (b_w b))
        /\ 0 <= ir_hold (w_r w1) < 2 ^ ir_bits (w_r w1) /\ 0 <= ir_bits (w_r w1) < 64
        /\ h1 = cat (is_codes (w_s (b_w b))) (is_lencode (w_s (b_w b)))
                    (BITSv (ir_hold (w_r w1)) (is_lenbits (w_s (b_w b))))
        /\ code_bits h1 <= ir_bits (w_r w1)
        /\ (forall j, 0 <= j < ir_have (w_r w1) -> 0 <= arr_get (ic_input (w_c w1)) (ir_next (w_r w1) + j) < 256)
        /\ agree_out [(bc_sp v - IB_FRAME + 144, 8)] M M1
    | ALeave w1 => exists R1 M1,
        msteps s6u_segs (mkst R (zw ls_H) M s6u_rom) (mkst R1 (zw AddrU.f_ib_in) M1 s6u_rom)
        /\ ib_mframe v M M1 /\ IBMEM v (bset_w b w1) I0 M1 /\ IBFIX v R1 /\ ir_have (w_r w1) = 0
        /\ getr R1 24 = zw (bc_W v + ir_put (w_r w1)) /\ getr R1 20 = zw (ir_left (w_r w1))
        /\ getr R1 10 = zw (bc_CP v) /\ getr R1 11 = zw (bc_sp v - IB_FRAME + 144) /\ getr R1 1 = zw ls_R
    | ARet _ _ => False
    end.
  Proof.
    induction k as [|k IH]; intros b I0 R M ext HM HF HV G18 G12 Hm T Hext Hcofs Hh Hb Hin Hk;
      pose proof C as C';
      destruct C' as [Cret Csp CZ CS CC CW DfZ DfS DfC DfW DZS DZC DZW DSC DSW DCW CI DIf DIZ DIS DIC DIW OZ OC OS OW
                      NI DNf DNZ DNS DNC DNW Sb];
      destruct Csp as (Csp1 & Csp2 & Csp3 & Csp4); destruct CS as (CS1 & CS2 & CS3);
      destruct CC as (CC1 & CC2 & CC3); destruct CI as (CI1 & CI2 & CI3); destruct NI as (NI1 & NI2 & NI3 & NI4);
      clear Cret DfZ DfC DfW DZS DZC DZW DSC DSW DCW DIZ DIS DIC DIW OZ OC OS OW DNZ DNS DNC DNW CZ CW Sb;
      pose proof HM as HM';
      destruct HM' as [Mrod _ _ _ _ _ _ Min Mnx (Hv0 & Hv1) _ _ _ Mtab Mfr MmF _ _ _ _ Marr];
      destruct (Mtab Hm) as (T104 & _ & T120 & _ & _);
      destruct Mfr as (_ & F136 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & F112 & _ & _ & _);
      pose proof HF as (F2 & F26 & F21 & F9 & F3 & F4); pose proof HV as (V8 & V24 & V10 & V27 & V19);
      destruct (ib_tab_cells v C _ M _ Mrod Marr Hcofs) as (TAB & TABr & TA0 & TAn);
      unfold IB_FRAME in *;
      pose proof (tab1_facts LENS _ _ ext (ir_hold (w_r (b_w b))) T ltac:(lia)) as (Ix & Rlb & Bcb & _);
      assert (P64 : 2 ^ ir_bits (w_r (b_w b)) <= 2 ^ 64) by (apply Z.pow_le_mono_r; lia).
    - (* no trips left: bits > 15, a hit *)
      rewrite decode_k_zero, code_at_cat. cbv beta.
      destruct (ls_hit1 M R (bc_S v) (ib_codeptr v (is_lencode (w_s (b_w b)))) (cext (is_lencode (w_s (b_w b))))
                  (ir_hold (w_r (b_w b))) (ir_bits (w_r (b_w b))) (is_lenbits (w_s (b_w b)))
                  (cat (is_codes (w_s (b_w b))) (is_lencode (w_s (b_w b))))
                  F26 V8 G18 G12 CS1 CS2 CS3 TA0 TAn ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) T104 TAB TABr
                  ltac:(cbn [Z.of_nat] in Hk; lia))
        as (R1 & MS & R1_11 & R1_12 & R1_23 & R1_25 & R1_14 & FR1).
      exists R1, M. split; [exact MS|]. split; [apply ib_mframe_refl|].
      split; [destruct b; exact HM|]. split; [unfold IBFIX; rewrite !FR1 by reflexivity; exact HF|].
      split; [unfold IBVARS; cbv zeta; rewrite !FR1 by reflexivity; repeat split; assumption|].
      split; [rewrite FR1 by reflexivity; exact G18|].
      split; [exact R1_11|]. split; [exact R1_12|]. split; [exact R1_23|]. split; [exact R1_25|].
      split; [exact R1_14|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
      split; [reflexivity|]. split; [exact Hh|]. split; [exact Hb|]. split; [reflexivity|].
      split; [cbn [Z.of_nat] in Hk; lia|]. split; [exact Hin | apply agree_out_refl].
    - destruct (Z_le_gt_dec (code_bits (cat (is_codes (w_s (b_w b))) (is_lencode (w_s (b_w b)))
                                             (BITSv (ir_hold (w_r (b_w b))) (is_lenbits (w_s (b_w b))))))
                            (ir_bits (w_r (b_w b)))) as [Hit|Miss].
      + (* a hit *)
        rewrite decode_k_hit by (rewrite code_at_cat; exact Hit). rewrite code_at_cat.
        destruct (ls_hit1 M R (bc_S v) (ib_codeptr v (is_lencode (w_s (b_w b)))) (cext (is_lencode (w_s (b_w b))))
                    (ir_hold (w_r (b_w b))) (ir_bits (w_r (b_w b))) (is_lenbits (w_s (b_w b)))
                    (cat (is_codes (w_s (b_w b))) (is_lencode (w_s (b_w b))))
                    F26 V8 G18 G12 CS1 CS2 CS3 TA0 TAn ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) T104 TAB TABr Hit)
          as (R1 & MS & R1_11 & R1_12 & R1_23 & R1_25 & R1_14 & FR1).
        exists R1, M. split; [exact MS|]. split; [apply ib_mframe_refl|].
        split; [destruct b; exact HM|]. split; [unfold IBFIX; rewrite !FR1 by reflexivity; exact HF|].
        split; [unfold IBVARS; cbv zeta; rewrite !FR1 by reflexivity; repeat split; assumption|].
        split; [rewrite FR1 by reflexivity; exact G18|].
        split; [exact R1_11|]. split; [exact R1_12|]. split; [exact R1_23|]. split; [exact R1_25|].
        split; [exact R1_14|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
        split; [reflexivity|]. split; [exact Hh|]. split; [exact Hb|]. split; [reflexivity|].
        split; [exact Hit|]. split; [exact Hin | apply agree_out_refl].
      + apply Z.gt_lt in Miss.
        destruct (Z.eq_dec (ir_have (w_r (b_w b))) 0) as [H0|H1].
        * (* no input: up to in() *)
          rewrite decode_k_leave by (first [rewrite code_at_cat; exact Miss | exact H0]).
          rewrite H0 in V10.
          destruct (ls_call1 M R (bc_sp v - 256) (bc_S v) (bc_CP v) (ib_codeptr v (is_lencode (w_s (b_w b))))
                      (cext (is_lencode (w_s (b_w b)))) (ir_hold (w_r (b_w b))) (ir_bits (w_r (b_w b)))
                      (is_lenbits (w_s (b_w b))) (cat (is_codes (w_s (b_w b))) (is_lencode (w_s (b_w b))))
                      F2 F26 V8 G18 G12 V10 F21 ltac:(lia) ltac:(rewrite Zminus_mod, Csp3; reflexivity) CS1 CS2 CS3
                      ltac:(lia) TA0 TAn ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) T104 TAB TABr F136 Miss)
            as (R1 & MS & R1_10 & R1_11 & R1_1 & FR1).
          exists R1, M. split; [exact MS|]. split; [apply ib_mframe_refl|].
          split; [destruct b; exact HM|]. split; [unfold IBFIX; rewrite !FR1 by reflexivity; exact HF|].
          split; [exact H0|]. rewrite !FR1 by reflexivity.
          split; [exact V27|]. split; [exact V19|]. split; [exact R1_10|]. split; [exact R1_11 | exact R1_1].
        * (* one byte off next, then the head again *)
          rewrite decode_k_pull by (first [rewrite code_at_cat; exact Miss | exact H1]).
          destruct Hv1 as [Hv1|Hv1]; [contradiction|].
          assert (Hh31 : ir_have (w_r (b_w b)) < 2 ^ 31) by (clear - Hv1 CI3 NI3; lia).
          assert (Hnx : 1 <= I0 + ir_next (w_r (b_w b)) < 2 ^ 63 - 1) by (clear - Hv1 Hv0 H1 NI1 NI2 NI4 CI1 CI2; lia).
          assert (HnF : I0 + ir_next (w_r (b_w b)) + 1 <= bc_sp v - 256
                        \/ bc_sp v - 256 + 256 <= I0 + ir_next (w_r (b_w b))) by (clear - Hv1 Hv0 H1 DIf DNf; lia).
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
          destruct (ls_pull1 M R (bc_sp v - 256) (bc_S v) (ib_codeptr v (is_lencode (w_s (b_w b))))
                      (cext (is_lencode (w_s (b_w b)))) (ir_hold (w_r (b_w b))) (ir_bits (w_r (b_w b)))
                      (is_lenbits (w_s (b_w b))) (ir_have (w_r (b_w b))) (I0 + ir_next (w_r (b_w b)))
                      (arr_get (ic_input (w_c (b_w b))) (ir_next (w_r (b_w b))))
                      (cat (is_codes (w_s (b_w b))) (is_lencode (w_s (b_w b))))
                      F2 F26 V8 G18 V24 G12 V10 F9 ltac:(lia) ltac:(rewrite Zminus_mod, Csp3; reflexivity) CS1 CS2 CS3
                      TA0 TAn Hh ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Hnx Hby ltac:(clear - DfS; lia)
                      ltac:(lia) F112 T120 T104 TAB TABr Mnx Cby ltac:(intros x Hx; apply MmF; lia) Miss)
            as (R1 & MS1 & R1_8 & R1_18 & R1_24 & R1_12 & R1_10 & FR1).
          assert (HF1 : IBFIX v R1) by (unfold IBFIX; rewrite !FR1 by reflexivity; exact HF).
          assert (HV1 : IBVARS v (pull1 (b_w b)) R1).
          { unfold IBVARS. cbv zeta. rewrite Ph, Pb, Pv. split; [exact R1_8|]. split; [exact R1_24|].
            split; [exact R1_10|]. rewrite !FR1 by reflexivity. split; [exact V27| exact V19]. }
          specialize (IH (bset_w b (pull1 (b_w b))) I0 R1 _ ext HM1 HF1 HV1
                        ltac:(cbn [b_w bset_w]; rewrite Pb; exact R1_18) ltac:(exact R1_12) Hm T Hext Hcofs Ph2
                        ltac:(cbn [b_w bset_w]; rewrite Pb; lia) Pin
                        ltac:(cbn [b_w bset_w]; rewrite Pb; cbn [Z.of_nat] in Hk |- *; lia)).
          change (b_w (bset_w b (pull1 (b_w b)))) with (pull1 (b_w b)) in IH.
          change (w_s (pull1 (b_w b))) with (w_s (b_w b)) in IH.
          change (w_c (pull1 (b_w b))) with (w_c (b_w b)) in IH.
          assert (MFw : ib_mframe v M (wbytes M (zw (bc_sp v - 256 + 144))
                                         (Z_to_le_bytes 8 (I0 + ir_next (w_r (b_w b)) + 1))))
            by (apply ib_mframe_w; unfold IB_FRAME; rewrite ?length_Z_to_le_bytes; lia).
          destruct (DECODE_k k (is_lencode (w_s (b_w b))) (fun h => BITSv h (is_lenbits (w_s (b_w b)))) code_bits
                      (pull1 (b_w b))) as [h1 w2 | w2 | rc w2]; [| | exact IH].
          -- destruct IH as (R2 & M2 & MS2 & MF2 & HM2 & HF2 & HV2 & Q18 & Q11 & Q12 & Q23 & Q25 & Q14 & Es & Ec & Ep
                             & El & Hh2 & Hb2 & Eh1 & Hcb2 & Hin2 & Ag2).
             exists R2, M2. split; [exact (msteps_trans s6u_segs _ _ _ MS1 MS2)|].
             split; [eapply ib_mframe_trans; [exact MFw | exact MF2]|].
             split; [exact HM2|]. split; [exact HF2|]. split; [exact HV2|]. split; [exact Q18|].
             split; [exact Q11|]. split; [exact Q12|]. split; [exact Q23|]. split; [exact Q25|]. split; [exact Q14|].
             split; [exact Es|]. split; [exact Ec|]. split; [exact Ep|]. split; [exact El|]. split; [exact Hh2|].
             split; [exact Hb2|]. split; [exact Eh1|]. split; [exact Hcb2|]. split; [exact Hin2|]. eapply agree_out_trans; [| exact Ag2]; apply agree_out_wbytes; [apply agree_out_refl | lia | rewrite length_Z_to_le_bytes; lia | rewrite length_Z_to_le_bytes; intros ?x ?Hx; cbn [in_franges]; lia].
          -- destruct IH as (R2 & M2 & MS2 & MF2 & HM2 & HF2 & Hz2 & Q27 & Q19 & Q10 & Q11 & Q1).
             exists R2, M2. split; [exact (msteps_trans s6u_segs _ _ _ MS1 MS2)|].
             split; [eapply ib_mframe_trans; [exact MFw | exact MF2]|].
             split; [exact HM2|]. split; [exact HF2|]. split; [exact Hz2|]. split; [exact Q27|].
             split; [exact Q19|]. split; [exact Q10|]. split; [exact Q11 | exact Q1].
  Qed.
End Loop1.
End FXG.
