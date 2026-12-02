(* ZIB_P, arm group Stored + Type + Done (g-residue): STORED's header over the walk's relation on the plain image, the
   P twin of                 (       ): the model's back_stored_am split at its NEEDBITS(32) (verbatim), and the
   machine's NEEDBITS(32) loop against it. In P's loop s2 = hold, s5 = bits, a0 = bits (the loop's copy), s4 = have,
   s9 = in_desc (          ). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InfBack.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Segs6p Callee6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflRod6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP Require Import IbCtx6p IbLib6p IbCb6p IbPull6p IbMem6p IbA_Stored1p
  IbA_Stored1bp IbA_Stored2p.
Import ListNotations.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*         ,      step 1 (proof only) *)
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

(* a register a callee kept: walk getr R' r back through the walks' keep facts (IbA_Stored2p's) *)
Local Ltac keepr :=
  repeat match goal with
  | H : forall q, @?P q -> getr ?R' q = getr ?R q |- context [getr ?R' ?r] => rewrite (H r) by reflexivity
  | H : forall q, getr ?R' q = getr ?R q |- context [getr ?R' ?r] => rewrite (H r)
  end.

(** ** The model: back_stored_am split at its NEEDBITS(32) *)
Definition sto_bb (w : iw) : iw :=
  wset_r w (irset_bits (irset_hold (w_r w) (Z.shiftr (ir_hold (w_r w)) (Z.land (ir_bits (w_r w)) 7)))
                       (wrap32 (ir_bits (w_r w) - Z.land (ir_bits (w_r w)) 7))).
Lemma bytebits_run : forall w, BYTEBITS w = ARun tt (sto_bb w).
Proof. reflexivity. Qed.

Definition sto_okw (w1 : iw) : iw :=
  wset_r (wset_s w1 (iset_length (w_s w1) (Z.land (ir_hold (w_r w1)) 65535))) (irset_bits (irset_hold (w_r w1) 0) 0).
Definition sto_badw (w1 : iw) : iw :=
  wset_s (wset_c w1 (icset_msg (w_c w1) MSG_invalid_stored_block_lengths)) (iset_mode (w_s w1) BAD).

Lemma sto_am_leave : forall w w1, NEEDBITS 32 (sto_bb w) = ALeave w1 -> back_stored_am w = ALeave w1.
Proof.
  intros w w1 HN. unfold back_stored_am, abind at 1. cbv beta. rewrite bytebits_run. cbv beta iota.
  unfold abind at 1. cbv beta. rewrite HN. reflexivity.
Qed.
Lemma sto_am_ok : forall w w1, NEEDBITS 32 (sto_bb w) = ARun tt w1 ->
  Z.land (ir_hold (w_r w1)) 65535 = Z.lxor (Z.shiftr (ir_hold (w_r w1)) 16) 65535 ->
  back_stored_am w = ARun true (sto_okw w1).
Proof.
  intros w w1 HN Hc. unfold back_stored_am, abind at 1. cbv beta. rewrite bytebits_run. cbv beta iota.
  unfold abind at 1. cbv beta. rewrite HN. cbv beta iota.
  cbv beta iota delta [abind HOLD gr aret us ur INITBITS negb].
  rewrite (proj2 (Z.eqb_eq _ _) Hc). reflexivity.
Qed.
Lemma sto_am_bad : forall w w1, NEEDBITS 32 (sto_bb w) = ARun tt w1 ->
  Z.land (ir_hold (w_r w1)) 65535 <> Z.lxor (Z.shiftr (ir_hold (w_r w1)) 16) 65535 ->
  back_stored_am w = ARun false (sto_badw w1).
Proof.
  intros w w1 HN Hc. unfold back_stored_am, abind at 1. cbv beta. rewrite bytebits_run. cbv beta iota.
  unfold abind at 1. cbv beta. rewrite HN. cbv beta iota.
  cbv beta iota delta [abind HOLD gr aret go_bad set_msg set_mode uc us negb].
  rewrite (proj2 (Z.eqb_neq _ _) Hc). reflexivity.
Qed.

(* the length check, as the model and as the machine state it *)
Lemma chk_iff : forall h, 0 <= h ->
  (Z.land h 65535 = Z.lxor (Z.shiftr h 16) 65535) <-> (Z.lxor (h / 2 ^ 16) (h mod 2 ^ 16) = 65535).
Proof.
  intros h Hh.
  replace (Z.land h 65535) with (h mod 2 ^ 16) by (change 65535 with (Z.ones 16); rewrite Z.land_ones by lia; reflexivity).
  rewrite Z.shiftr_div_pow2 by lia.
  set (a := h mod 2 ^ 16). set (c := h / 2 ^ 16).
  split; intros E.
  - rewrite E, <- Z.lxor_assoc, Z.lxor_nilpotent, Z.lxor_0_l. reflexivity.
  - rewrite <- E. rewrite <- Z.lxor_assoc, Z.lxor_nilpotent, Z.lxor_0_l. reflexivity.
Qed.

(* one back_step at STORED *)
Lemma back_step_stored : forall (b : @bst ZArmsGen.ib_inst ZArmsGen.ib_outst),
  is_mode (w_s (b_w b)) = STORED ->
  back_step ZArmsGen.ib_in ZArmsGen.ib_out b =
  match back_STORED ZArmsGen.ib_in ZArmsGen.ib_out b with
  | BOk _ _ b' => BOk bool true b'
  | BOut _ b' => BOut bool b'
  end.
Proof.
  intros b Hm. unfold back_step, bbind at 1, bgets at 1. rewrite Hm. cbv beta iota.
  change (STORED =? TYPE) with false. change (STORED =? STORED) with true. cbv iota.
  unfold bseq, bbind, bret. destruct (back_STORED ZArmsGen.ib_in ZArmsGen.ib_out b); reflexivity.
Qed.
Lemma back_STORED_eq : forall (b : @bst ZArmsGen.ib_inst ZArmsGen.ib_outst),
  back_STORED ZArmsGen.ib_in ZArmsGen.ib_out b =
  match lift ZArmsGen.ib_in back_stored_am b with
  | BOk _ ok b1 => if ok then
                     match bwhile 65537 sto_cond sto_body b1 with
                     | BOk _ _ b2 => BOk unit tt (bset_w b2 (wset_s (b_w b2) (iset_mode (w_s (b_w b2)) TYPE)))
                     | BOut _ b2 => BOut unit b2
                     end
                   else BOk unit tt b1
  | BOut _ b1 => BOut unit b1
  end.
Proof.
  intros b. unfold back_STORED, bbind at 1.
  destruct (lift ZArmsGen.ib_in back_stored_am b) as [[|] b1 | b1]; try reflexivity.
Qed.

(* pull1's registers at bits < 32 *)
Lemma pull1_hold : forall w, 0 <= ir_hold (w_r w) < 2 ^ ir_bits (w_r w) -> 0 <= ir_bits (w_r w) <= 24 ->
  0 <= arr_get (ic_input (w_c w)) (ir_next (w_r w)) < 256 ->
  ir_hold (w_r (pull1 w)) = ir_hold (w_r w) + arr_get (ic_input (w_c w)) (ir_next (w_r w)) * 2 ^ ir_bits (w_r w).
Proof.
  intros w Hh Hb Hby. unfold pull1. cbn [w_r wset_r ir_hold]. unfold shl64. rewrite Z.shiftl_mul_pow2 by lia.
  assert (P : 2 ^ ir_bits (w_r w) <= 2 ^ 24) by (apply Z.pow_le_mono_r; lia).
  rewrite (wrap64_id (_ * _)) by nia. apply wrap64_id. nia.
Qed.

Section Need.
  Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.
  Variable v : ibcv.
  Hypothesis C : ibctx v.

  (** NEEDBITS(32)'s loop, from its head: it runs to the check (ARun) or reaches in() with no input (ALeave, after
      taking every unread byte) *)
  Lemma sto_need : forall (k : nat) (b : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte),
    (* zlib 1.4 (                 , STATEMENT EDITS, read off inflateBack + 0x1dc .. + 0x248; see IbA_Stored1p):
       no register keeps in()'s descriptor (it is loaded from 120(sp) at the call): the parts `x25 = CP` are
       gone; put is s10 (x26), left s4 (x20) *)
    IBMEM v b I0 M -> IBFIX v R -> IBVARS v (b_w b) R -> getr R 10 = zw (ir_bits (w_r (b_w b))) ->
    (ir_bits (w_r (b_w b)) = 0 \/ ir_bits (w_r (b_w b)) = 8 \/ ir_bits (w_r (b_w b)) = 16
     \/ ir_bits (w_r (b_w b)) = 24) ->
    0 <= ir_hold (w_r (b_w b)) < 2 ^ ir_bits (w_r (b_w b)) ->
    (forall j, 0 <= j < ir_have (w_r (b_w b)) ->
               0 <= arr_get (ic_input (w_c (b_w b))) (ir_next (w_r (b_w b)) + j) < 256) ->
    32 <= ir_bits (w_r (b_w b)) + 8 * Z.of_nat k ->
    match NEEDBITS_k k 32 (b_w b) with
    | ARun _ w1 => exists R1 M1, msteps DPImg.psegs (mkst R (zw sto_H) M s6p_rom) (mkst R1 (zw sto_E) M1 s6p_rom)
        /\ ib_mframe v M M1 /\ IBMEM v (bset_w b w1) I0 M1 /\ IBFIX v R1 /\ IBVARS v w1 R1
        /\ 0 <= ir_hold (w_r w1) < 2 ^ 64 /\ ir_bits (w_r w1) = 32
        /\ (forall j, 0 <= j < ir_have (w_r w1) -> 0 <= arr_get (ic_input (w_c w1)) (ir_next (w_r w1) + j) < 256)
        /\ w_s w1 = w_s (b_w b) /\ ir_put (w_r w1) = ir_put (w_r (b_w b)) /\ ir_left (w_r w1) = ir_left (w_r (b_w b))
    | ALeave w1 => exists R1 M1, msteps DPImg.psegs (mkst R (zw sto_H) M s6p_rom) (mkst R1 (zw AddrP.f_ib_in) M1 s6p_rom)
        /\ ib_mframe v M M1 /\ IBMEM v (bset_w b w1) I0 M1 /\ IBFIX v R1 /\ ir_have (w_r w1) = 0
        /\ w1 = pulls (Z.to_nat (ir_have (w_r (b_w b)))) (b_w b)
        /\ getr R1 18 = zw (ir_hold (w_r w1)) /\ getr R1 22 = zw (ir_bits (w_r w1))
        /\ getr R1 26 = zw (bc_W v + ir_put (w_r w1)) /\ getr R1 20 = zw (ir_left (w_r w1))
        /\ getr R1 10 = zw (bc_CP v) /\ getr R1 11 = zw (bc_sp v - IB_FRAME + 128) /\ getr R1 1 = zw sto_R
        /\ getr R1 8 = zw (ir_bits (w_r w1))
        /\ (ir_bits (w_r w1) = 0 \/ ir_bits (w_r w1) = 8 \/ ir_bits (w_r w1) = 16 \/ ir_bits (w_r w1) = 24)
        /\ 0 <= ir_hold (w_r w1) < 2 ^ ir_bits (w_r w1)
        /\ ir_bits (w_r w1) = ir_bits (w_r (b_w b)) + 8 * ir_have (w_r (b_w b))
    | ARet _ _ => False
    end.
  Proof.
    induction k as [|k IH]; intros b I0 R M HM HF HV G10 Hb4 Hh Hin Hk.
    { exfalso. cbn in Hk. lia. }
    pose proof C as C'.
    destruct C' as [Cret Csp CZ CS CC CW DfZ DfS DfC DfW DZS DZC DZW DSC DSW DCW CI DIf DIZ DIS DIC DIW OZ OC OS OW
                    NI DNf DNZ DNS DNC DNW Sbl].
    destruct Csp as (Csp1 & Csp2 & Csp3 & Csp4). destruct CS as (CS1 & CS2 & CS3).
    destruct CC as (CC1 & CC2 & CC3). destruct CI as (CI1 & CI2 & CI3). destruct NI as (NI1 & NI2 & NI3 & NI4).
    clear Cret DfZ DfS DfC DfW DZS DZC DZW DSC DSW DCW DIZ DIS DIC DIW OZ OC OS OW DNZ DNS DNC DNW CZ CW.
    pose proof HM as HM'.
    destruct HM' as [_ _ _ _ _ _ _ Min Mnx (Hv0 & Hv1) _ _ _ _ Mfr MmF _ _ _ _].
    destruct Mfr as (_ & F120 & _).
    pose proof HF as (F2 & F26 & F22 & F9 & F23 & F24 & F3 & F4). pose proof HV as (V18 & V21 & V20 & V27 & V19).
    unfold IB_FRAME in *.
    destruct (Z.eq_dec (ir_have (w_r (b_w b))) 0) as [H0|H1].
    - (* no input: up to in() *)
      rewrite (needbits_k_leave k 32 (b_w b) ltac:(lia) H0).
      rewrite H0 in V20.
      destruct (sto_call M R (bc_sp v - 240) (bc_CP v) (ir_bits (w_r (b_w b))) F2 G10 V20 F120 F22 ltac:(lia)
                  ltac:(rewrite Zminus_mod, Csp3; reflexivity) ltac:(lia) ltac:(lia))
        as (R1 & MS & R1_10 & R1_11 & R1_1 & R1_8 & FR1).
      exists R1, M. split; [exact MS|]. split; [apply ib_mframe_refl|].
      split; [destruct b; exact HM|]. split; [unfold IBFIX; keepr; exact HF|].
      split; [exact H0|]. split; [rewrite H0; reflexivity|].
      split; [keepr; exact V18|]. split; [keepr; exact V21|]. split; [keepr; exact V27|]. split; [keepr; exact V19|].
      split; [exact R1_10|]. split; [exact R1_11|]. split; [exact R1_1|]. split; [exact R1_8|].
      split; [exact Hb4|]. split; [exact Hh | lia].
    - (* one byte off next *)
      rewrite (needbits_k_pull k 32 (b_w b) ltac:(lia) H1).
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
                                             * 2 ^ ir_bits (w_r (b_w b))) by (apply pull1_hold; lia).
      assert (Pb : ir_bits (w_r (pull1 (b_w b))) = ir_bits (w_r (b_w b)) + 8)
        by (unfold pull1; cbn [w_r wset_r ir_bits]; apply wrap32_id; lia).
      assert (Pv : ir_have (w_r (pull1 (b_w b))) = ir_have (w_r (b_w b)) - 1)
        by (unfold pull1; cbn [w_r wset_r ir_have]; apply wrap32_id; lia).
      assert (Pin : forall j, 0 <= j < ir_have (w_r (pull1 (b_w b))) ->
                    0 <= arr_get (ic_input (w_c (pull1 (b_w b)))) (ir_next (w_r (pull1 (b_w b))) + j) < 256).
      { intros j Hj. rewrite Pv in Hj. unfold pull1. cbn [w_c w_r wset_r ir_next].
        replace (ir_next (w_r (b_w b)) + 1 + j) with (ir_next (w_r (b_w b)) + (1 + j)) by lia. apply Hin. lia. }
      assert (Ph2 : 0 <= ir_hold (w_r (pull1 (b_w b))) < 2 ^ ir_bits (w_r (pull1 (b_w b)))).
      { rewrite Ph, Pb. pose proof (pull1_lt (ir_hold (w_r (b_w b))) (ir_bits (w_r (b_w b)))
                                     (arr_get (ic_input (w_c (b_w b))) (ir_next (w_r (b_w b)))) Hh ltac:(lia) Hby) as PL.
        assert (PP : 0 < 2 ^ ir_bits (w_r (b_w b))) by (apply Z.pow_pos_nonneg; lia).
        (*                nia on the four facts it needs (was over the whole context) *)
        first [ (clear - PL PP Hh Hby; nia) | nia ]. }
      destruct (Z_le_gt_dec (ir_bits (w_r (b_w b))) 16) as [B16|B24].
      + (* back to the head *)
        destruct (sto_step_h M R (bc_sp v - 240) (ir_hold (w_r (b_w b))) (ir_bits (w_r (b_w b))) (ir_have (w_r (b_w b)))
                    (I0 + ir_next (w_r (b_w b))) (arr_get (ic_input (w_c (b_w b))) (ir_next (w_r (b_w b))))
                    F2 V18 V21 G10 V20 ltac:(lia) Hh ltac:(lia) ltac:(lia) Hnx Hby HnF Mnx Cby
                    ltac:(intros x Hx; apply MmF; lia))
          as (R1 & MS1 & R1_18 & R1_21 & R1_10 & R1_20 & FR1).
        assert (HF1 : IBFIX v R1) by (unfold IBFIX; keepr; exact HF).
        assert (HV1 : IBVARS v (pull1 (b_w b)) R1).
        { unfold IBVARS. cbv zeta. rewrite Ph, Pb, Pv. split; [exact R1_18|]. split; [exact R1_21|].
          split; [exact R1_20|]. split; [keepr; exact V27| keepr; exact V19]. }
        specialize (IH (bset_w b (pull1 (b_w b))) I0 R1 _ HM1 HF1 HV1 ltac:(cbn [b_w bset_w]; rewrite Pb; exact R1_10)
                      ltac:(cbn [b_w bset_w]; rewrite Pb; lia) Ph2 Pin
                      ltac:(cbn [b_w bset_w]; rewrite Pb; lia)).
        cbn [b_w bset_w] in IH.
        destruct (NEEDBITS_k k 32 (pull1 (b_w b))) as [[] w2 | w2 | rc w2]; [| | exact IH].
        * destruct IH as (R2 & M2 & MS2 & MF2 & HM2 & HF2 & HV2 & Hh2 & Hb2 & Hin2 & Ks2 & Kp2 & Kl2).
          exists R2, M2. split; [exact (msteps_trans DPImg.psegs _ _ _ MS1 MS2)|].
          split; [eapply ib_mframe_trans; [| exact MF2]; apply ib_mframe_w; unfold IB_FRAME; rewrite ?length_Z_to_le_bytes;
                  lia|].
          split; [exact HM2|]. split; [exact HF2|]. split; [exact HV2|]. split; [exact Hh2|].
          split; [exact Hb2|]. split; [exact Hin2|]. split; [exact Ks2|]. split; [exact Kp2 | exact Kl2].
        * destruct IH as (R2 & M2 & MS2 & MF2 & HM2 & HF2 & Hz2 & E2 & IH).
          exists R2, M2. split; [exact (msteps_trans DPImg.psegs _ _ _ MS1 MS2)|].
          split; [eapply ib_mframe_trans; [| exact MF2]; apply ib_mframe_w; unfold IB_FRAME; rewrite ?length_Z_to_le_bytes;
                  lia|].
          split; [exact HM2|]. split; [exact HF2|]. split; [exact Hz2|].
          (*                the Z.to_nat step's lia on have's own facts (was 27.7 s over the whole context) *)
          split; [rewrite E2, Pv; replace (Z.to_nat (ir_have (w_r (b_w b)))) with (S (Z.to_nat (ir_have (w_r (b_w b)) - 1)))
                                    by (first [ (clear - Hv0 Hv1 H1; lia) | lia ]); reflexivity|].
          destruct IH as (Q18 & Q21 & Q27 & Q19 & Q10 & Q11 & Q1 & Q8 & Qb4 & Qh & Qbits).
          split; [exact Q18|]. split; [exact Q21|]. split; [exact Q27|]. split; [exact Q19|]. split; [exact Q10|].
          split; [exact Q11|]. split; [exact Q1|]. split; [exact Q8|]. split; [exact Qb4|].
          split; [exact Qh|].
          rewrite Qbits, Pb, Pv. lia.
      + (* the last byte: to the check *)
        assert (B24' : ir_bits (w_r (b_w b)) = 24) by lia.
        rewrite B24' in V21, G10, Hh, Ph, Pb.
        destruct (sto_step_e M R (bc_sp v - 240) (ir_hold (w_r (b_w b))) (ir_have (w_r (b_w b)))
                    (I0 + ir_next (w_r (b_w b))) (arr_get (ic_input (w_c (b_w b))) (ir_next (w_r (b_w b))))
                    F2 V18 V21 G10 V20 ltac:(lia) Hh ltac:(lia) Hnx Hby HnF Mnx Cby
                    ltac:(intros x Hx; apply MmF; lia))
          as (R1 & MS1 & R1_18 & R1_21 & R1_20 & FR1).
        rewrite (needbits_k_done k 32 (pull1 (b_w b)) ltac:(lia)).
        exists R1, (wbytes M (zw (bc_sp v - 240 + 128)) (Z_to_le_bytes 8 (I0 + ir_next (w_r (b_w b)) + 1))).
        split; [exact MS1|].
        split; [apply ib_mframe_w; unfold IB_FRAME; rewrite ?length_Z_to_le_bytes; lia|].
        split; [exact HM1|]. split; [unfold IBFIX; keepr; exact HF|].
        split.
        { unfold IBVARS. cbv zeta. rewrite Ph, Pb, Pv. split; [exact R1_18|]. split; [exact R1_21|].
          split; [exact R1_20|]. split; [keepr; exact V27| keepr; exact V19]. }
        split; [unfold pull1; cbn [w_r wset_r ir_hold]; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.wrap64_range|].
        split; [exact Pb|]. split; [exact Pin|]. split; [reflexivity|]. split; reflexivity.
  Qed.
End Need.
