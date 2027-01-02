(* E24b, IbA_LenSym4 (          ): the length code's second-level decode loop over        's relation. From the second
   level's head (ls_H2, after a link c), the model's DECODE_k (DECODE2's index and need) against the machine: a hit
   drops last.bits and here.bits and ends at the symbol's end (ls_E, length stored), a dry input at in()'s entry
   (ra = ls_R2). The C has dropped last.bits from s8 already, so s8 = bits - last.bits throughout. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6B Require Import IbCtx6 IbLib6 IbPull6 IbMem6 IbA_LenSym0 IbA_LenSym2
  IbA_LenTab IbA_LenSym3.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec.FPState}.
Section Loop2.
  Variable v : ibcv.
  Hypothesis C : ibctx v.

  Lemma ls_loop2 : forall (k : nat) (b : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte) (c : Z),
    IBMEM v b I0 M -> IBFIX v R -> is_mode (w_s (b_w b)) = LEN -> ib_cofs (is_lencode (w_s (b_w b))) ->
    getr R 8 = zw (ir_hold (w_r (b_w b))) -> getr R 18 = zw (ir_bits (w_r (b_w b))) ->
    getr R 25 = zw (ir_bits (w_r (b_w b)) - code_bits c) -> getr R 10 = zw (ir_have (w_r (b_w b))) ->
    getr R 24 = zw (bc_W v + ir_put (w_r (b_w b))) -> getr R 20 = zw (ir_left (w_r (b_w b))) ->
    getr R 13 = zw (ls_idx2 c (ir_hold (w_r (b_w b)))) -> getr R 11 = zw (ib_codeptr v (is_lencode (w_s (b_w b)))) ->
    getr R 27 = zw (code_bits c) -> getr R 26 = zw (c / 2 ^ 8) ->
    getr R 21 = zw (Z.ones (code_bits c + code_op c)) -> getr R 23 = zw (code_val c) ->
    0 <= c < 2 ^ 32 -> 1 <= code_op c -> code_bits c + code_op c <= 15 ->
    (forall h', 0 <= h' -> 0 <= ls_idx2 c h' < cext (is_lencode (w_s (b_w b)))
       /\ code_bits c + code_bits (cat (is_codes (w_s (b_w b))) (is_lencode (w_s (b_w b))) (ls_idx2 c h')) <= 15) ->
    0 <= ir_hold (w_r (b_w b)) < 2 ^ ir_bits (w_r (b_w b)) -> code_bits c <= ir_bits (w_r (b_w b)) < 64 ->
    (forall j, 0 <= j < ir_have (w_r (b_w b)) ->
               0 <= arr_get (ic_input (w_c (b_w b))) (ir_next (w_r (b_w b)) + j) < 256) ->
    15 < ir_bits (w_r (b_w b)) + 8 * Z.of_nat k ->
    match DECODE_k k (is_lencode (w_s (b_w b))) (ls_idx2 c) (fun here => wrap32 (code_bits c + code_bits here))
            (b_w b) with
    | ARun h2 w2 => exists R1 M1,
        msteps s6u_segs (mkst R (zw ls_H2) M s6u_rom) (mkst R1 (zw ls_E) M1 s6u_rom)
        /\ ib_mframe v M M1 /\ IBMEM v (bset_w b w2) I0 M1 /\ IBFIX v R1
        /\ getr R1 8 = zw (ir_hold (w_r w2) / 2 ^ code_bits c / 2 ^ code_bits h2)
        /\ getr R1 25 = zw (ir_bits (w_r w2) - code_bits c - code_bits h2)
        /\ getr R1 10 = zw (ir_have (w_r w2)) /\ getr R1 24 = zw (bc_W v + ir_put (w_r w2))
        /\ getr R1 20 = zw (ir_left (w_r w2)) /\ getr R1 12 = zw (code_val h2) /\ getr R1 13 = zw (code_op h2)
        /\ cell s6u_segs M1 (bc_S v + 108) 4 (code_val h2)
        /\ w_s w2 = w_s (b_w b) /\ w_c w2 = w_c (b_w b)
        /\ ir_put (w_r w2) = ir_put (w_r (b_w b)) /\ ir_left (w_r w2) = ir_left (w_r (b_w b))
        /\ 0 <= ir_hold (w_r w2) < 2 ^ ir_bits (w_r w2) /\ 0 <= ir_bits (w_r w2) < 64
        /\ h2 = cat (is_codes (w_s (b_w b))) (is_lencode (w_s (b_w b))) (ls_idx2 c (ir_hold (w_r w2)))
        /\ code_bits c + code_bits h2 <= ir_bits (w_r w2)
        /\ (forall j, 0 <= j < ir_have (w_r w2) -> 0 <= arr_get (ic_input (w_c w2)) (ir_next (w_r w2) + j) < 256)
    | ALeave w2 => exists R1 M1,
        msteps s6u_segs (mkst R (zw ls_H2) M s6u_rom) (mkst R1 (zw AddrU.f_ib_in) M1 s6u_rom)
        /\ ib_mframe v M M1 /\ IBMEM v (bset_w b w2) I0 M1 /\ IBFIX v R1 /\ ir_have (w_r w2) = 0
        /\ getr R1 24 = zw (bc_W v + ir_put (w_r w2)) /\ getr R1 20 = zw (ir_left (w_r w2))
        /\ getr R1 10 = zw (bc_CP v) /\ getr R1 11 = zw (bc_sp v - IB_FRAME + 144) /\ getr R1 1 = zw ls_R2
    | ARet _ _ => False
    end.
  Proof.
    induction k as [|k IH];
      intros b I0 R M c HM HF Hm Hcofs G8 G18 G24 G10 G27 G19 G13 G11 G25 G23 G20 G22 Hc Hop Hbo L2 Hh Hb Hin Hk;
      pose proof C as C';
      destruct C' as [Cret Csp CZ CS CC CW DfZ DfS DfC DfW DZS DZC DZW DSC DSW DCW CI DIf DIZ DIS DIC DIW OZ OC OS OW
                      NI DNf DNZ DNS DNC DNW Sb];
      destruct Csp as (Csp1 & Csp2 & Csp3 & Csp4); destruct CS as (CS1 & CS2 & CS3);
      destruct CC as (CC1 & CC2 & CC3); destruct CI as (CI1 & CI2 & CI3); destruct NI as (NI1 & NI2 & NI3 & NI4);
      clear Cret DfZ DfC DfW DZS DZC DZW DSC DSW DCW DIZ DIS DIC DIW OZ OC OS OW DNZ DNS DNC DNW CZ CW Sb;
      pose proof HM as HM';
      destruct HM' as [Mrod _ _ _ _ _ _ Min Mnx (Hv0 & Hv1) _ _ _ Mtab Mfr MmF _ MmS _ _ Marr];
      destruct (Mtab Hm) as (T104 & _ & _ & _ & _);
      destruct Mfr as (_ & F136 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _);
      pose proof HF as (F2 & F26 & F21 & F9 & F3 & F4);
      destruct (ib_tab_cells v C _ M _ Mrod Marr Hcofs) as (TAB & TABr & TA0 & TAn);
      unfold IB_FRAME in *;
      pose proof (code_bits_range c) as Rcb; pose proof (code_op_range c) as Rop;
      destruct (L2 (ir_hold (w_r (b_w b))) ltac:(lia)) as (Ix & Bsum);
      pose proof (code_bits_range (cat (is_codes (w_s (b_w b))) (is_lencode (w_s (b_w b)))
                                       (ls_idx2 c (ir_hold (w_r (b_w b)))))) as Rb2;
      assert (P64 : 2 ^ ir_bits (w_r (b_w b)) <= 2 ^ 64) by (apply Z.pow_le_mono_r; lia);
      assert (WS : forall x : word, bc_S v + 108 <= bv_unsigned x < bc_S v + 112 -> M x <> None)
        by (intros x Hx; apply MmS; lia).
    - (* no trips left: a hit *)
      rewrite decode_k_zero, code_at_cat. cbv beta.
      destruct (ls_hit2 M R (bc_S v) (ib_codeptr v (is_lencode (w_s (b_w b)))) (cext (is_lencode (w_s (b_w b))))
                  (ir_hold (w_r (b_w b))) (ir_bits (w_r (b_w b))) c
                  (cat (is_codes (w_s (b_w b))) (is_lencode (w_s (b_w b))))
                  G13 G11 G25 G23 G18 G24 G8 F26 CS1 CS2 CS3 TA0 TAn Hc ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
                  TAB TABr ltac:(lia) ltac:(cbn [Z.of_nat] in Hk; lia) WS)
        as (R1 & MS & R1_8 & R1_24 & R1_12 & R1_13 & FR1).
      eexists R1, _. split; [exact MS|].
      split; [apply ib_mframe_w; [lia | rewrite length_Z_to_le_bytes; lia | right; left; rewrite length_Z_to_le_bytes; lia]|].
      split; [destruct b; apply ibmem_sfree; [exact C | exact HM | right; left; rewrite length_Z_to_le_bytes; lia]|].
      split; [unfold IBFIX; rewrite !FR1 by reflexivity; exact HF|].
      split; [exact R1_8|]. split; [exact R1_24|]. rewrite !FR1 by reflexivity.
      split; [exact G10|]. split; [exact G27|]. split; [exact G19|]. split; [exact R1_12|]. split; [exact R1_13|].
      split; [apply cell_write_same; lia|].
      split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
      split; [exact Hh|]. split; [lia|]. split; [reflexivity|].
      split; [cbn [Z.of_nat] in Hk; lia | exact Hin].
    - destruct (Z_le_gt_dec (wrap32 (code_bits c + code_bits (cat (is_codes (w_s (b_w b))) (is_lencode (w_s (b_w b)))
                                                                   (ls_idx2 c (ir_hold (w_r (b_w b)))))))
                            (ir_bits (w_r (b_w b)))) as [Hit|Miss];
        rewrite wrap32_id in Hit || rewrite wrap32_id in Miss; try lia.
      + (* a hit *)
        rewrite decode_k_hit by (rewrite code_at_cat, wrap32_id by lia; exact Hit). rewrite code_at_cat.
        destruct (ls_hit2 M R (bc_S v) (ib_codeptr v (is_lencode (w_s (b_w b)))) (cext (is_lencode (w_s (b_w b))))
                    (ir_hold (w_r (b_w b))) (ir_bits (w_r (b_w b))) c
                    (cat (is_codes (w_s (b_w b))) (is_lencode (w_s (b_w b))))
                    G13 G11 G25 G23 G18 G24 G8 F26 CS1 CS2 CS3 TA0 TAn Hc ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
                    TAB TABr ltac:(lia) Hit WS)
          as (R1 & MS & R1_8 & R1_24 & R1_12 & R1_13 & FR1).
        eexists R1, _. split; [exact MS|].
        split; [apply ib_mframe_w; [lia | rewrite length_Z_to_le_bytes; lia | right; left; rewrite length_Z_to_le_bytes; lia]|].
        split; [destruct b; apply ibmem_sfree; [exact C | exact HM | right; left; rewrite length_Z_to_le_bytes; lia]|].
        split; [unfold IBFIX; rewrite !FR1 by reflexivity; exact HF|].
        split; [exact R1_8|]. split; [exact R1_24|]. rewrite !FR1 by reflexivity.
        split; [exact G10|]. split; [exact G27|]. split; [exact G19|]. split; [exact R1_12|]. split; [exact R1_13|].
        split; [apply cell_write_same; lia|].
        split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
        split; [exact Hh|]. split; [lia|]. split; [reflexivity|].
        split; [exact Hit | exact Hin].
      + apply Z.gt_lt in Miss.
        destruct (Z.eq_dec (ir_have (w_r (b_w b))) 0) as [H0|H1].
        * (* no input: up to in() *)
          rewrite decode_k_leave by (first [rewrite code_at_cat, wrap32_id by lia; exact Miss | exact H0]).
          rewrite H0 in G10.
          destruct (ls_call2 M R (bc_sp v - 256) (bc_S v) (bc_CP v) (ib_codeptr v (is_lencode (w_s (b_w b))))
                      (cext (is_lencode (w_s (b_w b)))) (ir_hold (w_r (b_w b))) (ir_bits (w_r (b_w b))) c
                      (cat (is_codes (w_s (b_w b))) (is_lencode (w_s (b_w b))))
                      F2 G13 G11 G25 G18 G10 F21 ltac:(lia) ltac:(rewrite Zminus_mod, Csp3; reflexivity) ltac:(lia)
                      TA0 TAn Hc ltac:(lia) ltac:(lia) ltac:(lia) TAB TABr F136 Miss)
            as (R1 & MS & R1_10 & R1_11 & R1_1 & FR1).
          exists R1, M. split; [exact MS|]. split; [apply ib_mframe_refl|].
          split; [destruct b; exact HM|]. split; [unfold IBFIX; rewrite !FR1 by reflexivity; exact HF|].
          split; [exact H0|]. rewrite !FR1 by reflexivity.
          split; [exact G27|]. split; [exact G19|]. split; [exact R1_10|]. split; [exact R1_11 | exact R1_1].
        * (* one byte off next, then the second level's head again *)
          rewrite decode_k_pull by (first [rewrite code_at_cat, wrap32_id by lia; exact Miss | exact H1]).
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
          destruct (L2 (ir_hold (w_r (pull1 (b_w b)))) ltac:(lia)) as (Ix' & _).
          rewrite Ph in Ix'.
          destruct (ls_pull2 M R (bc_sp v - 256) (bc_S v) (ib_codeptr v (is_lencode (w_s (b_w b))))
                      (cext (is_lencode (w_s (b_w b)))) (ir_hold (w_r (b_w b))) (ir_bits (w_r (b_w b))) c
                      (ir_have (w_r (b_w b))) (I0 + ir_next (w_r (b_w b)))
                      (arr_get (ic_input (w_c (b_w b))) (ir_next (w_r (b_w b))))
                      (cat (is_codes (w_s (b_w b))) (is_lencode (w_s (b_w b))))
                      F2 F26 G13 G11 G25 G18 G24 G8 G10 F9 G20 G22 ltac:(lia)
                      ltac:(rewrite Zminus_mod, Csp3; reflexivity) CS1 CS2 CS3 TA0 TAn Hc Hop Hbo Hh ltac:(lia)
                      ltac:(lia) ltac:(lia) ltac:(lia) Hnx Hby ltac:(clear - DfS; lia) ltac:(lia) T104 TAB TABr Mnx Cby
                      ltac:(intros x Hx; apply MmF; lia) Miss)
            as (R1 & MS1 & R1_8 & R1_18 & R1_24 & R1_10 & R1_13 & R1_11 & FR1).
          assert (HF1 : IBFIX v R1) by (unfold IBFIX; rewrite !FR1 by reflexivity; exact HF).
          specialize (IH (bset_w b (pull1 (b_w b))) I0 R1 _ c HM1 HF1 Hm Hcofs
                        ltac:(cbn [b_w bset_w]; rewrite Ph; exact R1_8) ltac:(cbn [b_w bset_w]; rewrite Pb; exact R1_18)
                        ltac:(cbn [b_w bset_w]; rewrite Pb; exact R1_24) ltac:(cbn [b_w bset_w]; rewrite Pv; exact R1_10)
                        ltac:(rewrite !FR1 by reflexivity; exact G27) ltac:(rewrite !FR1 by reflexivity; exact G19)
                        ltac:(cbn [b_w bset_w]; rewrite Ph; exact R1_13) ltac:(exact R1_11)
                        ltac:(rewrite !FR1 by reflexivity; exact G25) ltac:(rewrite !FR1 by reflexivity; exact G23)
                        ltac:(rewrite !FR1 by reflexivity; exact G20) ltac:(rewrite !FR1 by reflexivity; exact G22)
                        Hc Hop Hbo L2 Ph2 ltac:(cbn [b_w bset_w]; rewrite Pb; lia) Pin
                        ltac:(cbn [b_w bset_w]; rewrite Pb; cbn [Z.of_nat] in Hk |- *; lia)).
          change (b_w (bset_w b (pull1 (b_w b)))) with (pull1 (b_w b)) in IH.
          change (w_s (pull1 (b_w b))) with (w_s (b_w b)) in IH.
          change (w_c (pull1 (b_w b))) with (w_c (b_w b)) in IH.
          assert (MFw : ib_mframe v M (wbytes M (zw (bc_sp v - 256 + 144))
                                         (Z_to_le_bytes 8 (I0 + ir_next (w_r (b_w b)) + 1))))
            by (apply ib_mframe_w; unfold IB_FRAME; rewrite ?length_Z_to_le_bytes; lia).
          destruct (DECODE_k k (is_lencode (w_s (b_w b))) (ls_idx2 c) (fun here => wrap32 (code_bits c + code_bits here))
                      (pull1 (b_w b))) as [h2 w2 | w2 | rc w2]; [| | exact IH].
          -- destruct IH as (R2 & M2 & MS2 & MF2 & HM2 & HF2 & Q8 & Q24 & Q10 & Q27 & Q19 & Q12 & Q13 & Qc & Es & Ec & Ep
                             & El & Hh2 & Hb2 & Eh2 & Hcb2 & Hin2).
             exists R2, M2. split; [exact (msteps_trans s6u_segs _ _ _ MS1 MS2)|].
             split; [eapply ib_mframe_trans; [exact MFw | exact MF2]|].
             split; [exact HM2|]. split; [exact HF2|]. split; [exact Q8|]. split; [exact Q24|]. split; [exact Q10|].
             split; [exact Q27|]. split; [exact Q19|]. split; [exact Q12|]. split; [exact Q13|]. split; [exact Qc|].
             split; [exact Es|]. split; [exact Ec|]. split; [exact Ep|]. split; [exact El|]. split; [exact Hh2|].
             split; [exact Hb2|]. split; [exact Eh2|]. split; [exact Hcb2 | exact Hin2].
          -- destruct IH as (R2 & M2 & MS2 & MF2 & HM2 & HF2 & Hz2 & Q27 & Q19 & Q10 & Q11 & Q1).
             exists R2, M2. split; [exact (msteps_trans s6u_segs _ _ _ MS1 MS2)|].
             split; [eapply ib_mframe_trans; [exact MFw | exact MF2]|].
             split; [exact HM2|]. split; [exact HF2|]. split; [exact Hz2|]. split; [exact Q27|].
             split; [exact Q19|]. split; [exact Q10|]. split; [exact Q11 | exact Q1].
  Qed.
End Loop2.
End FXG.
