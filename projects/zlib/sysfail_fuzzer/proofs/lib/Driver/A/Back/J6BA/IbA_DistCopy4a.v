(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface InflateState InflateArms InfBack.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import Segs6a ShadowE1.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Back.J6BA Require Import IbCtx6a IbLib6a IbRt6a IbMem6a IbIn6a IbFp6a IbA_Sto6a IbA_DistCopy1a IbA_DistCopy2a IbA_DistCopy3a IbA_DistCopy5a.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac lia_nd := first [ (repeat match goal with H : _ \/ _ |- _ => clear H end; lia) | lia ].
Definition dk_w1 (w : iw) (cp : Z) : iw :=
  mkW (iset_length (w_s w) (is_length (w_s w) - cp)) (w_c w) (irset_left (w_r w) (ir_left (w_r w) - cp)).
Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.
Local Ltac symexF_acc_hook0 ::=
  lazymatch goal with
  | |- acc_in _ (zw (shadow_of _), _) => rewrite ShadowSym.shadow_of_div; symexF_acc_div
  | |- acc_in _ (zw ?E, _) =>
      lazymatch E with
      | context [zaluw] => idtac
      | ?X / 2 ^ 3 + ?c =>
          lazymatch goal with
          | |- acc_in ?RNG (_, ?n) =>
              match goal with
              | H : rng RNG (?P / 2 ^ 3 + c) ?len |- _ =>
                  lazymatch X with context [P] => idtac end;
                  apply (rng_acc_litZ RNG (P / 2 ^ 3 + c) len E n (Z.of_nat n));
                    [exact H | reflexivity | lia | Z.div_mod_to_equations; lia]
              end
          end
      | _ =>
          lazymatch goal with
          | |- acc_in ?RNG (_, ?n) =>
              match goal with
              | H : rng RNG ?lo ?len |- _ =>
                  lazymatch E with context [lo] => idtac end;
                  apply (rng_acc_litZ RNG lo len E n (Z.of_nat n)); [exact H | reflexivity | lia | lia]
              end
          end
      end
  end.
Local Ltac symexF_acc_hook ::=
  lazymatch goal with
  | |- acc_in ?RNG (zw (?X / 2 ^ 3 + ?c), ?n) =>
      match goal with
      | H : rng RNG (?P / 2 ^ 3 + c) ?len |- _ =>
          apply (rng_acc_litZ RNG (P / 2 ^ 3 + c) len (X / 2 ^ 3 + c) n (Z.of_nat n));
            [exact H | reflexivity | lia | Z.div_mod_to_equations; lia]
      end
  | |- acc_in ?RNG (zw ?E, ?n) =>
      match goal with
      | H : rng RNG ?lo ?len |- _ => apply (rng_acc_litZ RNG lo len E n (Z.of_nat n)); [exact H | reflexivity | lia | lia]
      end
  end.
Section Tail.
  Variable v : ibcv.
  Hypothesis C : ibctx v.
  Variable RNG : footprint.
  Hypothesis FP : IBFP v RNG.
  Local Abbreviation W := (bc_W v). Local Abbreviation WN := (bc_WN v).
  Local Abbreviation S := (bc_S v). Local Abbreviation FA := (fa_of (bc_sp v)).
  Lemma ibmem_bput_any : forall (b : ibst) (p I0 : Z) (M : word -> option byte),
    IBMEM v b I0 M -> IBMEM v (bput b p) I0 M.
  Proof.
    intros [[s c [nx hv pt lf hd bt i o rt]] bi bo] p I0 M HM. destruct HM. constructor; assumption.
  Qed.
  Lemma dk_tail : forall (b : ibst) (p0 I0 : Z) (R : bvmap 5 word) (M : word -> option byte) (from cp dp dn : Z),
    IBMEM v (bput (bset_w b (dk_w1 (b_w b) cp)) p0) I0 M -> IBFIXL v R -> IBVARS3S (b_w b) R ->
    getr R 10 = zw (W + ir_put (w_r (b_w b))) -> getr R 19 = zw (W + ir_put (w_r (b_w b))) ->
    getr R 12 = zw (dp - dn) -> getr R 13 = zw cp -> getr R 14 = zw cp ->
    getr R 20 = zw ((S + 108) / 2 ^ 3 + 2147450880) ->
    cell s6a_segs M (FA + 392) 8 (ir_left (w_r (b_w b))) ->
    cell s6a_segs M (S + 108) 4 (is_length (w_s (b_w b)) - cp) ->
    0 <= dp < 2 ^ 31 -> 0 <= dn < 2 ^ 31 -> from = ir_put (w_r (b_w b)) + (dp - dn) ->
    1 <= cp <= ir_left (w_r (b_w b)) -> ir_left (w_r (b_w b)) < 2 ^ 31 -> 0 <= ir_put (w_r (b_w b)) -> 0 <= from ->
    ir_put (w_r (b_w b)) + cp <= WN -> from + cp <= WN -> 0 <= is_length (w_s (b_w b)) - cp < 2 ^ 31 ->
    arr_len (is_window (w_s (b_w b))) = WN ->
    (forall i, 0 <= i < WN -> 0 <= arr_get (is_window (w_s (b_w b))) i < 256) ->
    exists R' M' pc', mstepsF s6a_segs RNG (mkst R (zw dk_L) M s6a_rom) (mkst R' (zw pc') M' s6a_rom)
      /\ ib_mframe v M M' /\ agree_out [(W + ir_put (w_r (b_w b)), cp); (FA + 392, 8)] M M'
      /\ IBMEM v (bset_w b (mct_w (b_w b) from cp)) I0 M' /\ IBFIXL v R' /\ IBVARS3S (mct_w (b_w b) from cp) R'
      /\ getr R' 19 = zw (ir_left (w_r (b_w b)) - cp)
      /\ getr R' 12 = zw (W + (ir_put (w_r (b_w b)) + cp))
      /\ (forall q, reg_in q [10; 11; 12; 14; 15; 16; 19]%bv = false -> getr R' q = getr R q)
      /\ (is_length (w_s (b_w b)) - cp <> 0 -> pc' = dk_H)
      /\ (is_length (w_s (b_w b)) - cp = 0 ->
          pc' = pcb_disp /\ cell s6a_segs M' (FA + 392) 8 (ir_left (w_r (b_w b)) - cp)).
  Proof using C FP.
    intros b p0 I0 R M from cp dp dn HM HF HV G10 G22 G12 G13 G14 G20 C400 C92 Hdp Hdn Ef Hc HL Hp Hf Hpc Hfc Hl
      Hwl Hwb.
    pose proof (bx_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (bx_S v C) as (CS1 & CS2 & CS3).
    pose proof (bx_W v C) as (CW1 & CW2 & CW3).
    pose proof (bx_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & Am_P & Am_W & _).
    pose proof (fa_of_bounds (bc_sp v)) as (Fa1 & Fa2). unfold IB_SAVE in *.
    assert (W47 : W + WN <= 2 ^ 47) by (clear - Am_W CW1; unfold amem_rng, SHB, HIGHMEM_LO in Am_W; lia).
    assert (S47 : S + 7176 <= 2 ^ 47) by (clear - Am_S; unfold amem_rng, SHB, HIGHMEM_LO in Am_S; lia).
    assert (AmF : amem_rng FA 472) by (clear - Am_F Fa1 Fa2; unfold amem_rng in *; lia).
    assert (DSF : S + 7176 <= FA \/ FA + 472 <= S).
    { assert (P : forall x, S <= x < S + 7176 -> ~ (FA <= x < FA + (bc_sp v - FA))).
      { intros x Hx. pose proof (proj1 (proj2 (bx_d_sS v C x Hx))) as H. lia. }
      pose proof (ptw_iv S 7176 FA (bc_sp v - FA) ltac:(lia) ltac:(lia) P). lia. }
    assert (DSW : S + 7176 <= W \/ W + WN <= S) by exact (bx_d_SW v C).
    assert (DFW : forall x, W <= x < W + WN -> ~ (FA <= x < bc_sp v)).
    { intros x Hx. exact (proj1 (proj2 (bx_d_sW v C x Hx))). }
    pose proof HF as (F2 & F8 & F9 & F23 & F24 & F3 & F4).
    set (b1 := bput (bset_w b (dk_w1 (b_w b) cp)) p0) in HM.
    destruct (dk_bytes v C RNG FP (Z.to_nat cp) b1 I0 R M from (ir_put (w_r (b_w b))) dp dn HM ltac:(lia)
                G10 G22 G12 ltac:(rewrite Z2Nat.id by lia; exact G14) F24 Hdp Hdn ltac:(rewrite Z2Nat.id; lia)
                Ef Hp Hf ltac:(rewrite Z2Nat.id by lia; exact Hpc) ltac:(rewrite Z2Nat.id by lia; exact Hfc) Hwl Hwb)
      as (R1 & M1 & MS1 & AO1 & MG1 & HM1 & R1_10 & R1_22 & R1_15 & R1_14 & FR1).
    rewrite Z2Nat.id in AO1, R1_10, R1_22, R1_15 by lia.
    assert (Dj : forall a n, (FA <= a /\ a + n <= bc_sp v) \/ (S <= a /\ a + n <= S + 7176) ->
                 disj_franges [(W + ir_put (w_r (b_w b)), cp)] a n).
    { intros a n H x Hx Hin. cbn [in_franges] in Hin. destruct Hin as [Hin|[]].
      destruct H as [H|H]; [exact (DFW x ltac:(lia) ltac:(lia)) | lia]. }
    assert (C400' : cell s6a_segs M1 (FA + 392) 8 (ir_left (w_r (b_w b))))
      by (eapply cell_agree_out; [exact AO1 | apply Dj; left; cbn; lia | lia | cbn; lia | exact C400]).
    assert (C92' : cell s6a_segs M1 (S + 108) 4 (is_length (w_s (b_w b)) - cp))
      by (eapply cell_agree_out; [exact AO1 | apply Dj; right; cbn; lia | lia | cbn; lia | exact C92]).
    pose proof (bm_fr _ _ _ _ HM1) as Hfr1.
    pose proof (bm_sh _ _ _ _ HM1) as (_ & _ & ZS1 & _).
    assert (Sh8 : cell s6a_segs M1 (shadow_of (S + 8)) 1 0)
      by (apply (shz0_cell s6a_segs M1 S 7176); [lia | lia | lia | exact ZS1 | lia]).
    assert (HFAb : 0 < FA < 2 ^ 59) by lia.
    assert (HSb : 0 < S < 2 ^ 47) by lia.
    assert (HPb : 0 <= W + (ir_put (w_r (b_w b)) + cp) < 2 ^ 48) by (clear - W47 Hpc Hp Hc CW1; lia).
    assert (Hcb : 0 <= cp <= ir_left (w_r (b_w b))) by lia.
    destruct (dk_end RNG M1 R1 FA S (W + (ir_put (w_r (b_w b)) + cp)) cp (is_length (w_s (b_w b)) - cp)
                (ir_left (w_r (b_w b)))
                ltac:(rewrite FR1 by reflexivity; exact F9) ltac:(rewrite R1_15; f_equal; lia)
                ltac:(rewrite FR1 by reflexivity; exact G13) ltac:(rewrite FR1 by reflexivity; exact G20)
                HFAb HSb CS3 HPb Hcb HL Hl DSF Am_S AmF ZS1
                ltac:(apply (ib_fslot v M1); [exact Hfr1 | unfold ib_fslots; cbn [In]; repeat (first [left; reflexivity | right])])
                C400' C92'
                ltac:(apply (ib_fslot v M1); [exact Hfr1 | unfold ib_fslots; cbn [In]; repeat (first [left; reflexivity | right])])
                Sh8
                ltac:(intros x Hx; apply (bm_map_f _ _ _ _ HM1); lia)
                (fp_frame472 v RNG FP C) (fp_S v RNG FP) (fp_shS v RNG FP C))
      as (R2 & MS2 & R2_22 & R2_12 & FR2).
    pose proof (ibmem_bput_any _ (ir_put (w_r (b_w b)) + cp) I0 M1 HM1) as HM2.
    assert (HF2 : IBFIXL v R2)
      by (unfold IBFIXL; rewrite !FR2 by reflexivity; rewrite !FR1 by reflexivity; exact HF).
    assert (HV2 : IBVARS3S (mct_w (b_w b) from cp) R2).
    { unfold IBVARS3S, mct_w. cbn [w_r irset_left irset_put ir_hold ir_bits ir_have].
      rewrite !FR2 by reflexivity. rewrite !FR1 by reflexivity. exact HV. }
    assert (FRt : forall q, reg_in q [10; 11; 12; 14; 15; 16; 19]%bv = false -> getr R2 q = getr R q).
    { intros q Hq. rewrite (FR2 q) by (eapply reg_in_sub; [| exact Hq]; reflexivity).
      apply FR1. eapply reg_in_sub; [| exact Hq]. reflexivity. }
    destruct (Z.eq_dec (is_length (w_s (b_w b)) - cp) 0) as [Z0|NZ].
    -
      rewrite (proj2 (Z.eqb_eq _ 0) Z0) in MS2.
      assert (AO2 : agree_out [(FA + 392, 8)] M1
                      (wbytes M1 (zw (FA + 392)) (Z_to_le_bytes 8 (ir_left (w_r (b_w b)) - cp)))).
      { apply agree_out_wbytes; [apply agree_out_refl | lia | rewrite length_Z_to_le_bytes; lia |].
        intros x Hx. cbn [in_franges]. rewrite length_Z_to_le_bytes in Hx. cbn in Hx. lia. }
      exists R2, (wbytes M1 (zw (FA + 392)) (Z_to_le_bytes 8 (ir_left (w_r (b_w b)) - cp))), pcb_disp.
      split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 MS2)|].
      split.
      { split; [intros x Hx; apply wbytes_grows, MG1, Hx|].
        intros x X1 X2 X3 X4 X5 X6 X7 X8. rewrite (AO2 x ltac:(cbn [in_franges]; lia_nd)). apply AO1.
        cbn [in_franges]. lia_nd. }
      split.
      { intros x Hx. cbn [in_franges] in Hx. rewrite (AO2 x ltac:(cbn [in_franges]; lia)). apply AO1.
        cbn [in_franges]. lia. }
      split; [exact (ibmem_f400 v _ I0 M1 _ C HM2)|].
      split; [exact HF2|]. split; [exact HV2|]. split; [exact R2_22|]. split; [exact R2_12|]. split; [exact FRt|].
      split; [intros NZ; contradiction|].
      intros _. split; [reflexivity | apply cell_write_same; lia].
    -
      rewrite (proj2 (Z.eqb_neq _ 0) NZ) in MS2.
      exists R2, M1, dk_H.
      split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 MS2)|].
      split.
      { split; [exact MG1|].
        intros x X1 X2 X3 X4 X5 X6 X7 X8. apply AO1. cbn [in_franges]. lia_nd. }
      split.
      { intros x Hx. cbn [in_franges] in Hx. apply AO1. cbn [in_franges]. lia. }
      split; [exact HM2|].
      split; [exact HF2|]. split; [exact HV2|]. split; [exact R2_22|]. split; [exact R2_12|]. split; [exact FRt|].
      split; [intros _; reflexivity|].
      intros Z0. contradiction.
  Qed.
End Tail.
End FXG.
