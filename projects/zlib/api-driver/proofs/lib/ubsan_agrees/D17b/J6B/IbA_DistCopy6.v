(* E24b, IbA_DistCopy6 (       ): a trip from the byte loop on over        's relation. From dc_L (after a path of
   IbA_DistCopy1 or ROOM's IbA_DistCopy3: length already stored as length - cp) through the byte loop (IbA_DistCopy4)
   and the trip's end: MATCH's head again while length - cp <> 0, else the dispatch with a1 = LEN. The state is
   mct_w (IbA_DistCopy5), the model's match_copy_trip on either path. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InfBack.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U Require Import Segs6u.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U Require Import InflRod6.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6B Require Import IbCtx6 IbLib6 IbMem6 IbA_DistS IbA_DistCopy0 IbA_DistCopy1
  IbA_DistCopy2 IbA_DistCopy4 IbA_DistCopy5.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec.FPState}.
Section Go.
  Variable v : ibcv.
  Hypothesis C : ibctx v.

  Lemma dc_go : forall (b : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte) (from cp dp dn : Z),
    IBMEM v b I0 M -> IBFIX v R ->
    getr R 8 = zw (ir_hold (w_r (b_w b))) -> getr R 25 = zw (ir_bits (w_r (b_w b))) ->
    getr R 10 = zw (ir_have (w_r (b_w b))) ->
    getr R 11 = zw (dp - dn) -> getr R 12 = zw cp -> getr R 13 = zw (bc_W v + ir_put (w_r (b_w b))) ->
    getr R 26 = zw (bc_W v + ir_put (w_r (b_w b))) -> getr R 20 = zw (ir_left (w_r (b_w b)) - cp) ->
    0 <= dp < 2 ^ 31 -> 0 <= dn < 2 ^ 31 -> from = ir_put (w_r (b_w b)) + (dp - dn) ->
    1 <= cp -> 0 <= ir_put (w_r (b_w b)) -> 0 <= from ->
    ir_put (w_r (b_w b)) + cp <= bc_WN v -> from + cp <= bc_WN v ->
    is_mode (w_s (b_w b)) = LEN -> 0 <= is_length (w_s (b_w b)) - cp < 2 ^ 31 ->
    arr_len (is_window (w_s (b_w b))) = bc_WN v ->
    (forall i, 0 <= i < bc_WN v -> 0 <= arr_get (is_window (w_s (b_w b))) i < 256) ->
    cell s6u_segs M (bc_S v + 108) 4 (is_length (w_s (b_w b)) - cp) ->
    cell s6u_segs M (bc_S v + 112) 4 (is_offset (w_s (b_w b))) ->
    exists R' M' pc', msteps s6u_segs (mkst R (zw dc_L) M s6u_rom) (mkst R' (zw pc') M' s6u_rom)
      /\ ib_mframe v M M' /\ IBMEM v (bset_w b (mct_w (b_w b) from cp)) I0 M' /\ IBFIX v R'
      /\ IBVARS v (mct_w (b_w b) from cp) R'
      /\ cell s6u_segs M' (bc_S v + 108) 4 (is_length (w_s (b_w b)) - cp)
      /\ cell s6u_segs M' (bc_S v + 112) 4 (is_offset (w_s (b_w b)))
      /\ (is_length (w_s (b_w b)) - cp <> 0 -> pc' = dist_M)
      /\ (is_length (w_s (b_w b)) - cp = 0 -> pc' = pcb_disp /\ getr R' 11 = zw LEN).
  Proof.
    intros b I0 R M from cp dp dn HM HF G8 G24 G10 G11 G12 G13 G23 G19 Hdp Hdn Ef Hc Hp Hf Hpc Hfc Hm Hl Hwl Hwb C92 C96.
    pose proof C as C'.
    destruct C' as [_ Csp _ CS _ CW _ _ _ _ _ _ _ _ DSW _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _].
    destruct CS as (CS1 & CS2 & CS3). destruct CW as (CW1 & CW2 & CW3).
    pose proof HF as (F2 & F26 & F21 & F9 & F3 & F4).
    (* the byte loop *)
    destruct (dc_bytes v C (Z.to_nat cp) b I0 R M from (ir_put (w_r (b_w b))) dp dn HM ltac:(lia) G11
                ltac:(rewrite Z2Nat.id by lia; exact G12) G13 G23 F9 Hdp Hdn Ef Hp Hf
                ltac:(rewrite Z2Nat.id by lia; exact Hpc) ltac:(rewrite Z2Nat.id by lia; exact Hfc) Hwl Hwb)
      as (R1 & M1 & MS1 & AO1 & MG1 & HM1 & R1_12 & R1_27 & FR1).
    rewrite Z2Nat.id in AO1, R1_27 by lia.
    assert (HMt : IBMEM v (bset_w b (mct_w (b_w b) from cp)) I0 M1).
    { apply (ibmem_same v _ I0 M1 (mct_w (b_w b) from cp) HM1); try reflexivity; repeat split; reflexivity. }
    assert (Dj : forall a n, bc_S v <= a -> a + n <= bc_S v + 7176 ->
                 disj_franges [(bc_W v + ir_put (w_r (b_w b)), cp)] a n).
    { intros a n H1 H2 x Hx Hin. cbn [in_franges] in Hin. lia. }
    assert (C92' : cell s6u_segs M1 (bc_S v + 108) 4 (is_length (w_s (b_w b)) - cp))
      by (eapply cell_agree_out; [exact AO1 | apply Dj; cbn; lia | lia | cbn; lia | exact C92]).
    assert (C96' : cell s6u_segs M1 (bc_S v + 112) 4 (is_offset (w_s (b_w b))))
      by (eapply cell_agree_out; [exact AO1 | apply Dj; cbn; lia | lia | cbn; lia | exact C96]).
    assert (MF1 : ib_mframe v M M1).
    { split; [exact MG1|]. intros x X1 X2 X3 X4 X5. apply AO1. cbn [in_franges]. lia. }
    assert (HV1 : IBVARS v (mct_w (b_w b) from cp) R1).
    { unfold IBVARS, mct_w. cbv zeta. cbn [w_r irset_left irset_put ir_hold ir_bits ir_have ir_put ir_left].
      rewrite !FR1 by reflexivity. split; [exact G8|]. split; [exact G24|]. split; [exact G10|].
      split; [rewrite R1_27; f_equal; lia | rewrite FR1 by reflexivity; exact G19]. }
    assert (HF1 : IBFIX v R1) by (unfold IBFIX; rewrite !FR1 by reflexivity; exact HF).
    destruct (Z.eq_dec (is_length (w_s (b_w b)) - cp) 0) as [Z0|NZ].
    - (* length 0: the dispatch *)
      pose proof HMt as HMt'. destruct HMt' as [_ Mmode _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _].
      destruct (dc_end_done M1 R1 (bc_S v) LEN ltac:(rewrite FR1 by reflexivity; exact F26) CS1 CS2 CS3
                  ltac:(unfold LEN; lia) ltac:(rewrite <- Z0; exact C92') ltac:(rewrite <- Hm; exact Mmode))
        as (R2 & MS2 & R2_11 & FR2).
      exists R2, M1, pcb_disp. split; [exact (msteps_trans s6u_segs _ _ _ MS1 MS2)|].
      split; [exact MF1|]. split; [exact HMt|].
      split; [unfold IBFIX; rewrite !FR2 by reflexivity; exact HF1|].
      split; [unfold IBVARS; cbv zeta; rewrite !FR2 by reflexivity; exact HV1|].
      split; [exact C92'|]. split; [exact C96'|].
      split; [intros E; contradiction | intros _; split; [reflexivity | exact R2_11]].
    - (* length left: MATCH's head *)
      destruct (dc_end_more M1 R1 (bc_S v) (is_length (w_s (b_w b)) - cp) ltac:(rewrite FR1 by reflexivity; exact F26)
                  CS1 CS2 CS3 ltac:(lia) C92')
        as (R2 & MS2 & FR2).
      exists R2, M1, dist_M. split; [exact (msteps_trans s6u_segs _ _ _ MS1 MS2)|].
      split; [exact MF1|]. split; [exact HMt|].
      split; [unfold IBFIX; rewrite !FR2 by reflexivity; exact HF1|].
      split; [unfold IBVARS; cbv zeta; rewrite !FR2 by reflexivity; exact HV1|].
      split; [exact C92'|]. split; [exact C96'|].
      split; [intros _; reflexivity | intros E; contradiction].
  Qed.
End Go.
End FXG.
