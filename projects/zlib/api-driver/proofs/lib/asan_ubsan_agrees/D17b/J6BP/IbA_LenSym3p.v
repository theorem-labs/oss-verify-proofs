(*         (ZIB_P,           ): the P twin of           's                  the length code's first-level decode loop
   over        's relation (J6BP r1). P's loop is cut at its have test ls_H (IbA_LenSym1p), entered after a miss, so
   the statement is DECODE_k (S k) at a state that misses: a pull, then a hit at here (ls_B) or the have test again;
   no input at in()'s entry (ra = ls_R). s8 holds here.bits all along, so the registers are IBFIXL's (IbCtx6p, J6BP r2).
   Also: the code tables lie apart from the frame ([ib_tab_frame]). NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InfBack InflateGarbBase
  InflateInv InflateInvTab.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflRod6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP Require Import IbCtx6p IbLib6p IbPull6p IbRomL6p IbA_LenSym0p IbA_LenSym1p
  IbA_LenTabp.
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

Lemma rod_below_img : ROD6P_HI <= AddrP.img_hi.
Proof. apply Z.leb_le. vm_compute. reflexivity. Qed.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

(** a code table lies apart from inflateBack's frame and the 4096 bytes below it *)
Lemma ib_tab_frame : forall (v : ibcv) (p : codeptr), ibctx v -> ib_cofs p ->
  ib_codeptr v p + 4 * cext p <= bc_sp v - IB_FRAME - 4096 \/ bc_sp v <= ib_codeptr v p.
Proof.
  intros v p C Hp. destruct C as [_ Csp _ CS _ _ _ DfS _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _].
  destruct Csp as (Csp1 & Csp2 & Csp3 & Csp4). destruct CS as (CS1 & CS2 & CS3).
  pose proof ib_fixed_ranges as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8). pose proof rod_below_img as RB.
  unfold IB_FRAME in *.
  destruct p as [o| |]; cbn [ib_codeptr cext ib_cofs] in *; unfold IB_LENFIX, IB_DISTFIX in *; lia.
Qed.

Section Loop1.
  Variable v : ibcv.
  Hypothesis C : ibctx v.

  (* zlib 1.4 (                 , STATEMENT EDIT, read off inflateBack + 0x900 .. + 0x998): here.bits is in s9
     (x25; 1.3.1: s8), in()'s descriptor is no longer in a register (it is loaded from FR + 120 at the call), put is
     in s10 (x26) and left in s4 (x20). The premise and the conclusion `x25 = in()'s descriptor` are gone. *)
  Lemma ls_loop1 : forall (k : nat) (b : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte) (ext : Z),
    IBMEM v b I0 M -> IBFIXL v R -> IBVARS v (b_w b) R ->
    getr R 8 = zw (ir_bits (w_r (b_w b))) -> getr R 10 = zw (ib_codeptr v (is_lencode (w_s (b_w b)))) ->
    getr R 11 = zw (is_lenbits (w_s (b_w b))) ->
    is_mode (w_s (b_w b)) = LEN ->
    tab_ok LENS (cat (is_codes (w_s (b_w b))) (is_lencode (w_s (b_w b)))) (is_lenbits (w_s (b_w b))) ext = true ->
    ext <= cext (is_lencode (w_s (b_w b))) -> ib_cofs (is_lencode (w_s (b_w b))) ->
    0 <= ir_hold (w_r (b_w b)) < 2 ^ ir_bits (w_r (b_w b)) -> 0 <= ir_bits (w_r (b_w b)) < 64 ->
    (forall j, 0 <= j < ir_have (w_r (b_w b)) ->
               0 <= arr_get (ic_input (w_c (b_w b))) (ir_next (w_r (b_w b)) + j) < 256) ->
    15 < ir_bits (w_r (b_w b)) + 8 * Z.of_nat (S k) ->
    ir_bits (w_r (b_w b)) < code_bits (cat (is_codes (w_s (b_w b))) (is_lencode (w_s (b_w b)))
                                          (BITSv (ir_hold (w_r (b_w b))) (is_lenbits (w_s (b_w b))))) ->
    match DECODE_k (S k) (is_lencode (w_s (b_w b))) (fun h => BITSv h (is_lenbits (w_s (b_w b)))) code_bits (b_w b) with
    | ARun h1 w1 => exists R1 M1,
        msteps DPImg.psegs (mkst R (zw ls_H) M s6p_rom) (mkst R1 (zw ls_B) M1 s6p_rom)
        /\ ib_mframe v M M1 /\ IBMEM v (bset_w b w1) I0 M1 /\ IBFIXL v R1 /\ IBVARS v w1 R1
        /\ getr R1 10 = zw (ib_codeptr v (is_lencode (w_s (b_w b)))) /\ getr R1 11 = zw (is_lenbits (w_s (b_w b)))
        /\ getr R1 12 = zw (ib_codeptr v (is_lencode (w_s (b_w b)))
                            + 4 * BITSv (ir_hold (w_r w1)) (is_lenbits (w_s (b_w b))))
        /\ getr R1 25 = zw (code_bits h1)
        /\ w_s w1 = w_s (b_w b) /\ w_c w1 = w_c (b_w b)
        /\ ir_put (w_r w1) = ir_put (w_r (b_w b)) /\ ir_left (w_r w1) = ir_left (w_r (b_w b))
        /\ 0 <= ir_hold (w_r w1) < 2 ^ ir_bits (w_r w1) /\ 0 <= ir_bits (w_r w1) < 64
        /\ h1 = cat (is_codes (w_s (b_w b))) (is_lencode (w_s (b_w b)))
                    (BITSv (ir_hold (w_r w1)) (is_lenbits (w_s (b_w b))))
        /\ code_bits h1 <= ir_bits (w_r w1)
        /\ (forall j, 0 <= j < ir_have (w_r w1) -> 0 <= arr_get (ic_input (w_c w1)) (ir_next (w_r w1) + j) < 256)
    | ALeave w1 => exists R1 M1,
        msteps DPImg.psegs (mkst R (zw ls_H) M s6p_rom) (mkst R1 (zw AddrP.f_ib_in) M1 s6p_rom)
        /\ ib_mframe v M M1 /\ IBMEM v (bset_w b w1) I0 M1 /\ IBFIXL v R1
        /\ ir_have (w_r w1) = 0
        /\ getr R1 26 = zw (bc_W v + ir_put (w_r w1)) /\ getr R1 20 = zw (ir_left (w_r w1))
        /\ getr R1 10 = zw (bc_CP v) /\ getr R1 11 = zw (bc_sp v - IB_FRAME + 128) /\ getr R1 1 = zw ls_R
    | ARet _ _ => False
    end.
  Proof.
    induction k as [|k IH]; intros b I0 R M ext HM HF HV G8 G10 G11 Hm T Hext Hcofs Hh Hb Hin Hk Miss;
      pose proof C as C';
      destruct C' as [Cret Csp CZ CS CC CW DfZ DfS DfC DfW DZS DZC DZW DSC DSW DCW CI DIf DIZ DIS DIC DIW OZ OC OS OW
                      NI DNf DNZ DNS DNC DNW Sb];
      destruct Csp as (Csp1 & Csp2 & Csp3 & Csp4); destruct CS as (CS1 & CS2 & CS3);
      destruct CC as (CC1 & CC2 & CC3); destruct CI as (CI1 & CI2 & CI3); destruct NI as (NI1 & NI2 & NI3 & NI4);
      clear Cret DfZ DfC DfW DZS DZC DZW DSC DSW DCW DIZ DIS DIC DIW OZ OC OS OW DNZ DNS DNC DNW CZ CW Sb;
      pose proof HM as HM';
      destruct HM' as [Mrod _ _ _ _ _ _ Min Mnx (Hv0 & Hv1) _ _ _ Mtab Mfr MmF _ _ _ _ Marr];
      destruct (Mtab Hm) as (T104 & _ & T120 & _ & _);
      destruct Mfr as (_ & F120 & _);
      pose proof HF as (F2 & F26 & F22 & F9 & F23 & F3 & F4); pose proof HV as (V18 & V21 & V20 & V27 & V19);
      destruct (ib_tab_cells v C _ M _ Mrod Marr Hcofs) as (TAB & TABr & TA0 & TAn);
      pose proof (ib_tab_frame v _ C Hcofs) as TF;
      unfold IB_FRAME in *;
      pose proof (tab1_facts LENS _ _ ext (ir_hold (w_r (b_w b))) T ltac:(lia)) as (Ix & Rlb & Bcb & _);
      cbv zeta in Ix, Bcb;
      (destruct (Z.eq_dec (ir_have (w_r (b_w b))) 0) as [H0|H1];
       [ (* no input: up to in() *)
         rewrite decode_k_leave by (first [rewrite code_at_cat; exact Miss | exact H0]);
         rewrite H0 in V20;
         destruct (ls_call M R (bc_sp v - 240) (bc_CP v) F2 V20 F22 ltac:(lia)
                     ltac:(rewrite Zminus_mod, Csp3; reflexivity) ltac:(lia) F120)
           as (R1 & MS & R1_10 & R1_11 & R1_1 & FR1);
         exists R1, M; split; [exact MS|]; split; [apply ib_mframe_refl|];
         split; [destruct b; exact HM|]; split; [unfold IBFIXL; rewrite !FR1 by reflexivity; exact HF|];
         split; [exact H0|]; rewrite !FR1 by reflexivity;
         split; [exact V27|]; split; [exact V19|]; split; [exact R1_10|]; split; [exact R1_11 | exact R1_1]
       | ]).
    all: rewrite decode_k_pull by (first [rewrite code_at_cat; exact Miss | exact H1]).
    all: destruct Hv1 as [Hv1|Hv1]; [contradiction|].
    all: assert (Hb40 : 0 <= ir_bits (w_r (b_w b)) <= 40)
           by (rewrite ?Nat2Z.inj_succ in Hk; cbn [Z.of_nat] in Hk; lia).
    all: assert (Hh31 : ir_have (w_r (b_w b)) < 2 ^ 31) by (clear - Hv1 CI3 NI3; lia).
    all: assert (Hnx : 1 <= I0 + ir_next (w_r (b_w b)) < 2 ^ 63 - 1) by (clear - Hv1 Hv0 H1 NI1 NI2 NI4 CI1 CI2; lia).
    all: assert (HnF : I0 + ir_next (w_r (b_w b)) + 1 <= bc_sp v - 240 + 128
                       \/ bc_sp v - 240 + 136 <= I0 + ir_next (w_r (b_w b))) by (clear - Hv1 Hv0 H1 DIf DNf; lia).
    all: pose proof (Min 0 ltac:(lia)) as Cby; cbv beta in Cby; rewrite Z.mul_0_r, !Z.add_0_r in Cby.
    all: pose proof (Hin 0 ltac:(lia)) as Hby; rewrite Z.add_0_r in Hby.
    all: pose proof (ibmem_pull1 v C b I0 M HM ltac:(lia)) as HM1; unfold IB_FRAME in HM1.
    all: assert (Ph : ir_hold (w_r (pull1 (b_w b)))
                      = ir_hold (w_r (b_w b)) + arr_get (ic_input (w_c (b_w b))) (ir_next (w_r (b_w b)))
                                                * 2 ^ ir_bits (w_r (b_w b))) by (apply pull1_hold40; lia).
    all: assert (Pb : ir_bits (w_r (pull1 (b_w b))) = ir_bits (w_r (b_w b)) + 8)
           by (unfold pull1; cbn [w_r wset_r ir_bits]; apply wrap32_id; lia).
    all: assert (Pv : ir_have (w_r (pull1 (b_w b))) = ir_have (w_r (b_w b)) - 1)
           by (unfold pull1; cbn [w_r wset_r ir_have]; apply wrap32_id; lia).
    all: assert (Pin : forall j, 0 <= j < ir_have (w_r (pull1 (b_w b))) ->
                       0 <= arr_get (ic_input (w_c (pull1 (b_w b)))) (ir_next (w_r (pull1 (b_w b))) + j) < 256)
           by (intros j Hj; rewrite Pv in Hj; unfold pull1; cbn [w_c w_r wset_r ir_next];
               replace (ir_next (w_r (b_w b)) + 1 + j) with (ir_next (w_r (b_w b)) + (1 + j)) by lia; apply Hin; lia).
    all: assert (Ph2 : 0 <= ir_hold (w_r (pull1 (b_w b))) < 2 ^ ir_bits (w_r (pull1 (b_w b))))
           by (rewrite Ph, Pb; apply pull1_lt40; lia).
    all: pose proof (tab1_facts LENS _ _ ext (ir_hold (w_r (pull1 (b_w b)))) T ltac:(lia)) as (Ix' & _ & Bcb' & _).
    all: cbv zeta in Ix', Bcb'; rewrite Ph in Ix', Bcb'.
    all: assert (MFw : ib_mframe v M (wbytes M (zw (bc_sp v - 240 + 128))
                                        (Z_to_le_bytes 8 (I0 + ir_next (w_r (b_w b)) + 1))))
           by (apply ib_mframe_w; unfold IB_FRAME; rewrite ?length_Z_to_le_bytes; lia).
    all: assert (HV1 : forall R1, getr R1 18 = zw (ir_hold (w_r (b_w b)) + arr_get (ic_input (w_c (b_w b)))
                                                   (ir_next (w_r (b_w b))) * 2 ^ ir_bits (w_r (b_w b))) ->
                       getr R1 22 = zw (ir_bits (w_r (b_w b)) + 8) -> getr R1 21 = zw (ir_have (w_r (b_w b)) - 1) ->
                       getr R1 26 = getr R 26 -> getr R1 20 = getr R 20 -> IBVARS v (pull1 (b_w b)) R1)
           by (intros R1 Q18 Q21 Q20 Q27 Q19; unfold IBVARS; cbv zeta; rewrite Ph, Pb, Pv;
               split; [exact Q18|]; split; [exact Q21|]; split; [exact Q20|]; rewrite Q27, Q19;
               split; [exact V27 | exact V19]).
    all: destruct (Z_le_gt_dec (code_bits (cat (is_codes (w_s (b_w b))) (is_lencode (w_s (b_w b)))
                                   (BITSv (ir_hold (w_r (b_w b)) + arr_get (ic_input (w_c (b_w b)))
                                           (ir_next (w_r (b_w b))) * 2 ^ ir_bits (w_r (b_w b)))
                                          (is_lenbits (w_s (b_w b))))))
                               (ir_bits (w_r (b_w b)) + 8)) as [Hit|Miss'].
    (* a hit after the byte (one trip left, or more) *)
    1, 3: destruct (ls_pull_hit M R (bc_sp v - 240) (ib_codeptr v (is_lencode (w_s (b_w b))))
                      (cext (is_lencode (w_s (b_w b)))) (ir_hold (w_r (b_w b))) (ir_bits (w_r (b_w b)))
                      (is_lenbits (w_s (b_w b))) (ir_have (w_r (b_w b))) (I0 + ir_next (w_r (b_w b)))
                      (arr_get (ic_input (w_c (b_w b))) (ir_next (w_r (b_w b))))
                      (cat (is_codes (w_s (b_w b))) (is_lencode (w_s (b_w b))))
                      F2 G10 G11 V18 V21 G8 V20 ltac:(lia) ltac:(rewrite Zminus_mod, Csp3; reflexivity) TA0 TAn
                      Hh Hb40 ltac:(lia) ltac:(lia) Hnx Hby HnF ltac:(lia) ltac:(lia) TAB Mnx Cby
                      ltac:(intros x Hx; apply MmF; lia) Hit)
            as (R1 & MS1 & R1_18 & R1_21 & R1_8 & R1_20 & R1_12 & R1_24 & FR1);
          first [rewrite decode_k_zero
                | rewrite decode_k_hit by (rewrite code_at_cat; change (w_s (pull1 (b_w b))) with (w_s (b_w b));
                                           rewrite Ph, Pb; exact Hit)];
          rewrite code_at_cat; change (w_s (pull1 (b_w b))) with (w_s (b_w b));
          exists R1, (wbytes M (zw (bc_sp v - 240 + 128)) (Z_to_le_bytes 8 (I0 + ir_next (w_r (b_w b)) + 1)));
          split; [exact MS1|]; split; [exact MFw|]; split; [exact HM1|];
          split; [unfold IBFIXL; rewrite !FR1 by reflexivity; exact HF|];
          split; [apply HV1; [exact R1_18 | exact R1_21 | exact R1_20 | apply FR1; reflexivity | apply FR1; reflexivity]|];
          split; [rewrite FR1 by reflexivity; exact G10|]; split; [rewrite FR1 by reflexivity; exact G11|];
          split; [rewrite Ph; exact R1_12|]; split; [rewrite Ph; exact R1_24|];
          split; [reflexivity|]; split; [reflexivity|]; split; [reflexivity|]; split; [reflexivity|];
          split; [exact Ph2|]; split; [rewrite Pb; lia|]; split; [reflexivity|];
          split; [rewrite Ph, Pb; exact Hit | exact Pin].
    (* one trip left and still a miss: impossible, here.bits <= lenbits <= 15 < bits + 8 *)
    - exfalso. rewrite ?Nat2Z.inj_succ in Hk. cbn [Z.of_nat] in Hk. lia.
    (* more trips and still a miss: the have test again, then the trips left *)
    - apply Z.gt_lt in Miss'.
      destruct (ls_pull_miss M R (bc_sp v - 240) (ib_codeptr v (is_lencode (w_s (b_w b))))
                  (cext (is_lencode (w_s (b_w b)))) (ir_hold (w_r (b_w b))) (ir_bits (w_r (b_w b)))
                  (is_lenbits (w_s (b_w b))) (ir_have (w_r (b_w b))) (I0 + ir_next (w_r (b_w b)))
                  (arr_get (ic_input (w_c (b_w b))) (ir_next (w_r (b_w b))))
                  (cat (is_codes (w_s (b_w b))) (is_lencode (w_s (b_w b))))
                  F2 G10 G11 V18 V21 G8 V20 ltac:(lia) ltac:(rewrite Zminus_mod, Csp3; reflexivity) TA0 TAn
                  Hh Hb40 ltac:(lia) ltac:(lia) Hnx Hby HnF ltac:(lia) ltac:(lia) TAB Mnx Cby
                  ltac:(intros x Hx; apply MmF; lia) Miss')
        as (R1 & MS1 & R1_18 & R1_21 & R1_8 & R1_20 & R1_12 & R1_24 & FR1).
      assert (HF1 : IBFIXL v R1) by (unfold IBFIXL; rewrite !FR1 by reflexivity; exact HF).
      assert (HV1' : IBVARS v (pull1 (b_w b)) R1)
        by (apply HV1; [exact R1_18 | exact R1_21 | exact R1_20 | apply FR1; reflexivity | apply FR1; reflexivity]).
      specialize (IH (bset_w b (pull1 (b_w b))) I0 R1 _ ext HM1 HF1 HV1'
                    ltac:(cbn [b_w bset_w]; rewrite Pb; exact R1_8)
                    ltac:(rewrite FR1 by reflexivity; exact G10) ltac:(rewrite FR1 by reflexivity; exact G11)
                    Hm T Hext Hcofs Ph2
                    ltac:(cbn [b_w bset_w]; rewrite Pb; lia) Pin
                    ltac:(cbn [b_w bset_w]; rewrite Pb; rewrite !Nat2Z.inj_succ in Hk |- *; lia)
                    ltac:(cbn [b_w bset_w]; change (w_s (pull1 (b_w b))) with (w_s (b_w b)); rewrite Ph, Pb;
                          exact Miss')).
      change (b_w (bset_w b (pull1 (b_w b)))) with (pull1 (b_w b)) in IH.
      change (w_s (pull1 (b_w b))) with (w_s (b_w b)) in IH.
      change (w_c (pull1 (b_w b))) with (w_c (b_w b)) in IH.
      destruct (DECODE_k (S k) (is_lencode (w_s (b_w b))) (fun h => BITSv h (is_lenbits (w_s (b_w b)))) code_bits
                  (pull1 (b_w b))) as [h1 w2 | w2 | rc w2]; [| | exact IH].
      + destruct IH as (R2 & M2 & MS2 & MF2 & HM2 & HF2 & HV2 & Q10 & Q11 & Q12 & Q24 & Es & Ec & Ep & El
                        & Hh2 & Hb2 & Eh1 & Hcb2 & Hin2).
        exists R2, M2. split; [exact (msteps_trans DPImg.psegs _ _ _ MS1 MS2)|].
        split; [eapply ib_mframe_trans; [exact MFw | exact MF2]|].
        split; [exact HM2|]. split; [exact HF2|]. split; [exact HV2|]. split; [exact Q10|].
        split; [exact Q11|]. split; [exact Q12|]. split; [exact Q24|].
        split; [exact Es|]. split; [exact Ec|]. split; [exact Ep|]. split; [exact El|]. split; [exact Hh2|].
        split; [exact Hb2|]. split; [exact Eh1|]. split; [exact Hcb2 | exact Hin2].
      + destruct IH as (R2 & M2 & MS2 & MF2 & HM2 & HF2 & Hz2 & Q27 & Q19 & Q10 & Q11 & Q1).
        exists R2, M2. split; [exact (msteps_trans DPImg.psegs _ _ _ MS1 MS2)|].
        split; [eapply ib_mframe_trans; [exact MFw | exact MF2]|].
        split; [exact HM2|]. split; [exact HF2|]. split; [exact Hz2|]. split; [exact Q27|].
        split; [exact Q19|]. split; [exact Q10|]. split; [exact Q11 | exact Q1].
  Qed.
End Loop1.
End FXG.
