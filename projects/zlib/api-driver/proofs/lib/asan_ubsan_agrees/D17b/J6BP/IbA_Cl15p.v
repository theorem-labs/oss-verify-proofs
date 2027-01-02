(* ZIB_P, IbA_Cl15p (mmap-port): the P twin of              (       ): CODELENS's repeat code 16 over the relation, on
   IbA_Cl4p's walks: NEEDBITS(here.bits + 2) with at most one byte (or in() refusing, through in_fail_s1); then have = 0
   is "invalid bit length repeat" (cl16_bad: +0xef8 reloads strm and goes through the message tail +0xdc0 to the
   dispatch), else len = lens[have - 1], copy = 3 + BITS(2) (cl16_fin) and the shared end (IbA_Cl12p.cl_tail_rel). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InfBack InflateInvDec
  InfBackClinv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflRod6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP Require Import IbCtx6p IbLib6p IbPull6p IbMem6p IbMem8p IbA_Tab5p IbA_Cl1p
  IbA_Cl2p IbA_Cl3p IbA_Cl4p IbA_ClMp IbA_Cl9p IbA_Cl11p IbA_Cl12p IbA_Cl13p.
Import ListNotations.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*         ,      step 1 (proof only) *)
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section ClR16.
  Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.
  Variable v : ibcv.
  Hypothesis C : ibctx v.

  (** (16) from NEEDBITS's end (model state at bx, NEEDBITS run from w0) to the end of the trip *)
  Lemma cl_r16_after : forall (bx : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte) (here : Z) (w0 : iw),
    code_val here = 16 -> NEEDBITS (code_bits here + 2) w0 = ARun tt (b_w bx) ->
    (* zlib 1.4 (                 , STATEMENT EDITS in this text, as IbA_Cl9p / IbA_Cl12p): the spill is
       out at FR + 16; here.bits is s9 (x25); in()'s descriptor is not kept in a register (the part
       `x25 = CP` is gone); the trip ends with s0 = state + 160 *)
    IBMEM v bx I0 M -> IBFIXK v R -> IBVARS v (b_w bx) R ->
    cell DPImg.psegs M (bc_sp v - IB_FRAME + 16) 8 AddrP.f_ib_out ->
    getr R 25 = zw (code_bits here) ->
    0 <= here < 2 ^ 32 -> 1 <= code_bits here <= 7 -> code_bits here + 2 <= ir_bits (w_r (b_w bx)) < 64 ->
    0 <= ir_hold (w_r (b_w bx)) < 2 ^ ir_bits (w_r (b_w bx)) ->
    (forall j, 0 <= j < ir_have (w_r (b_w bx)) ->
               0 <= arr_get (ic_input (w_c (b_w bx))) (ir_next (w_r (b_w bx)) + j) < 256) ->
    clcells v (w_s (b_w bx)) M ->
    257 <= is_nlen (w_s (b_w bx)) <= 286 -> 1 <= is_ndist (w_s (b_w bx)) <= 30 ->
    0 <= is_have (w_s (b_w bx)) < is_nlen (w_s (b_w bx)) + is_ndist (w_s (b_w bx)) ->
    match abind (cl_need here) cl_end w0 with
    | ARun true w' => exists R1 M1 pc1, msteps DPImg.psegs (mkst R (zw cl_E16) M s6p_rom) (mkst R1 (zw pc1) M1 s6p_rom)
        /\ ib_mframe v M M1
        /\ pc1 = (if is_have (w_s w') <? is_nlen (w_s w') + is_ndist (w_s w') then cl_H else cl_X)
        /\ IBMEM v (bset_w bx w') I0 M1 /\ IBFIX v R1 /\ IBVARS v w' R1 /\ getr R1 12 = zw (is_nlen (w_s w'))
        /\ getr R1 8 = zw (bc_S v + 160) /\ cell DPImg.psegs M1 (bc_sp v - IB_FRAME + 16) 8 AddrP.f_ib_out
        /\ clcells v (w_s w') M1
        /\ 0 <= ir_bits (w_r w') < 64 /\ 0 <= ir_hold (w_r w') < 2 ^ ir_bits (w_r w')
        /\ (forall j, 0 <= j < ir_have (w_r w') -> 0 <= arr_get (ic_input (w_c w')) (ir_next (w_r w') + j) < 256)
        /\ is_mode (w_s w') = is_mode (w_s (b_w bx))
    | ARun false w' => exists R1 M1, msteps DPImg.psegs (mkst R (zw cl_E16) M s6p_rom) (mkst R1 (zw pcb_disp) M1 s6p_rom)
        /\ ib_mframe v M M1 /\ IBMEM v (bset_w bx w') I0 M1 /\ IBFIX v R1 /\ IBVARS v w' R1
        /\ getr R1 10 = zw (is_mode (w_s w'))
    | _ => False
    end.
  Proof.
    intros bx I0 R M here w0 Hv NB HM HF HV C0 G24 Hhe Hcb Hb Hh Hin CC Hnl Hnd Hhv.
    pose proof C as C'.
    destruct C' as [_ Csp CZ CS _ _ DfZ DfS _ _ DZS _ _ _ _ _ _ _ _ _ _ _ _ _ OS _ _ _ _ _ _ _ Sb].
    destruct Csp as (Csp1 & Csp2 & Csp3 & Csp4). destruct CS as (CS1 & CS2 & CS3). destruct CZ as (CZ1 & CZ2 & CZ3).
    pose proof HM as HM'. destruct HM' as [Mrod _ _ _ _ _ _ _ _ _ _ _ _ _ Mfr _ MmZ MmS _ _ Marr].
    destruct Mfr as (_ & _ & _ & _ & F96 & _).
    destruct Marr as (_ & _ & _ & Cln & _ & _ & Bln & _ & _ & _ & _).
    pose proof HF as (F2 & F26 & F22 & F27 & F23 & F3 & F4). pose proof HV as (V18 & V21 & V20 & V27 & V19).
    destruct CC as (C132 & C136 & C140 & C104 & C120).
    unfold IB_FRAME in *.
    set (w2 := b_w bx) in *.
    assert (H64 : 0 <= ir_hold (w_r w2) < 2 ^ 64).
    { split; [lia|]. eapply Z.lt_le_trans; [apply Hh|]. apply Z.pow_le_mono_r; lia. }
    pose proof (code_bits_range here) as Rb.
    destruct (Z.eq_dec (is_have (w_s w2)) 0) as [H0|H1].
    - (* have = 0: invalid bit length repeat *)
      assert (E : abind (cl_need here) cl_end w0 = ARun false (badw (dropw (code_bits here) w2))).
      { unfold abind at 1. rewrite (need16_bad here w0 w2 Hv NB H0). reflexivity. }
      rewrite E.
      rewrite H0 in C140.
      destruct (cl16_bad M R (bc_sp v - 240) (bc_S v) (bc_ZP v) AddrP.f_ib_out (ir_hold (w_r w2))
                  (ir_bits (w_r w2)) (code_bits here)
                  F2 F26 F27 V18 V21 G24 ltac:(lia) ltac:(rewrite Zminus_mod, Csp3; reflexivity) ltac:(lia) CS3
                  ltac:(lia) CZ3 ltac:(vm_compute; split; [discriminate | reflexivity])
                  H64 ltac:(lia) ltac:(lia) ltac:(clear - DZS; lia) ltac:(clear - DfZ; lia) C140 C0 F96
                  ltac:(intros x Hx; apply MmZ; lia) ltac:(intros x Hx; apply MmS; lia))
        as (R1 & MS1 & R1_9 & R1_10 & R1_18 & R1_21 & FR1).
      assert (Ed : ir_hold (w_r (dropw (code_bits here) w2)) = ir_hold (w_r w2) / 2 ^ code_bits here)
        by (unfold dropw; cbn [w_r wset_r ir_hold irset_bits irset_hold]; apply Z.shiftr_div_pow2; lia).
      assert (Ebd : ir_bits (w_r (dropw (code_bits here) w2)) = ir_bits (w_r w2) - code_bits here)
        by (unfold dropw; cbn [w_r wset_r ir_bits irset_bits irset_hold]; apply wrap32_id; lia).
      assert (HMd : IBMEM v (bset_w bx (dropw (code_bits here) w2)) I0 M)
        by (apply (ibmem_same v bx I0 M _ HM); try reflexivity; repeat split).
      pose proof (ibmem_gobad v C (bset_w bx (dropw (code_bits here) w2)) I0 M MSG_invalid_bit_length_repeat HMd) as HM1.
      change (ib_msg_addr MSG_invalid_bit_length_repeat) with AddrP.a_inflateBack_9 in HM1.
      cbn [b_w bset_w] in HM1.
      exists R1. eexists. split; [exact MS1|].
      split; [eapply ib_mframe_trans; [| apply ib_mframe_w; rewrite ?length_Z_to_le_bytes; lia];
              apply ib_mframe_w; rewrite ?length_Z_to_le_bytes; lia|].
      split; [exact HM1|].
      split; [apply IBFIXK_fix; [unfold IBFIXK; rewrite !FR1 by reflexivity; exact HF | exact R1_9]|].
      split.
      { unfold IBVARS. cbv zeta. cbn [badw w_r wset_s wset_c]. rewrite Ed, Ebd. split; [exact R1_18|].
        split; [exact R1_21|]. rewrite !FR1 by reflexivity. split; [exact V20|]. split; [exact V27 | exact V19]. }
      exact R1_10.
    - (* have > 0: len = lens[have - 1] *)
      assert (E : abind (cl_need here) cl_end w0
                  = cl_end (Some (arr_get (is_lens (w_s w2)) (is_have (w_s w2) - 1), 3 + rep_b here 2 w2))
                           (rep_w here 2 w2)).
      { unfold abind at 1. rewrite (need16 here w0 w2 Hv NB H1). reflexivity. }
      rewrite E.
      set (h := is_have (w_s w2)) in *.
      set (prev := arr_get (is_lens (w_s w2)) (h - 1)) in *.
      pose proof (Cln (h - 1) ltac:(lia)) as Cpv. fold prev in Cpv.
      pose proof (Bln (h - 1) ltac:(lia)) as Hpv. fold prev in Hpv.
      destruct (cl16_fin M R (bc_sp v - 240) (bc_S v) AddrP.f_ib_out (ir_hold (w_r w2)) (ir_bits (w_r w2))
                  (code_bits here) h prev F2 F26 F23 V18 V21 G24
                  ltac:(lia) ltac:(rewrite Zminus_mod, Csp3; reflexivity) ltac:(vm_compute; split; [discriminate | reflexivity])
                  ltac:(lia) ltac:(lia) CS3 H64 ltac:(lia) ltac:(lia) ltac:(lia) Hpv C140 Cpv C0)
        as (R1 & MS1 & R1_10 & R1_13 & R1_18 & R1_21 & R1_9 & FR1).
      rewrite <- (rep_b_eq here 2 w2) in R1_13 by lia.
      rewrite <- (rep_w_hold here 2 w2) in R1_18 by lia.
      rewrite <- (rep_w_bits here 2 w2) in R1_21 by lia.
      assert (Rb2 : 0 <= rep_b here 2 w2 < 4)
        by (rewrite rep_b_eq by lia; change 4 with (2 ^ 2); apply Z.mod_pos_bound; lia).
      assert (HM3 : IBMEM v (bset_w bx (rep_w here 2 w2)) I0 M)
        by (apply (ibmem_same v bx I0 M _ HM); try reflexivity; repeat split).
      assert (HK1 : IBFIXK v R1) by (unfold IBFIXK; rewrite !FR1 by reflexivity; exact HF).
      assert (HV3 : IBVARS v (rep_w here 2 w2) R1).
      { unfold IBVARS. cbv zeta. split; [exact R1_18|]. split; [exact R1_21|]. rewrite !FR1 by reflexivity.
        split; [exact V20|]. split; [exact V27 | exact V19]. }
      pose proof (cl_tail_rel v C (bset_w bx (rep_w here 2 w2)) I0 R1 M prev (3 + rep_b here 2 w2) HM3 HK1 HV3
                    R1_9 C0 R1_10 R1_13 Hpv ltac:(lia)
                    ltac:(unfold clcells; auto 6) Hnl Hnd Hhv) as P.
      cbv zeta in P. cbn [b_w bset_w] in P.
      revert P. destruct (cl_end (Some (prev, 3 + rep_b here 2 w2)) (rep_w here 2 w2)) as [[|] w' | wl | rc w'];
        intros P; [| | destruct P | destruct P].
      + destruct P as (R2 & M2 & pc2 & MS2 & MF2 & Epc & HM2 & HF2 & HV2 & G12 & G252 & C02 & CC2 & Er & Ec & Em).
        exists R2, M2, pc2. split; [exact (msteps_trans DPImg.psegs _ _ _ MS1 MS2)|].
        split; [exact MF2|]. split; [exact Epc|]. split; [exact HM2|]. split; [exact HF2|]. split; [exact HV2|].
        split; [exact G12|]. split; [exact G252|]. split; [exact C02|]. split; [exact CC2|].
        rewrite Er, Ec. rewrite (rep_w_bits here 2 w2) by lia. rewrite (rep_w_hold here 2 w2) by lia.
        split; [lia|].
        split.
        { split; [apply Z.div_pos; [apply Z.div_pos; [lia | apply Z.pow_pos_nonneg; lia] | apply Z.pow_pos_nonneg; lia]|].
          apply shiftr_lt_pow2; [| lia].
          split; [apply Z.div_pos; [lia | apply Z.pow_pos_nonneg; lia] | apply shiftr_lt_pow2; lia]. }
        split; [exact Hin | rewrite Em; reflexivity].
      + destruct P as (R2 & M2 & MS2 & Rest). exists R2, M2.
        split; [exact (msteps_trans DPImg.psegs _ _ _ MS1 MS2) | exact Rest].
  Qed.

  (** repeat code 16 from here: NEEDBITS (at most one byte, or in() refusing), then the end *)
  Lemma cl_r16_rel : forall (bx : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte) (here : Z),
    clc v bx I0 R M here -> code_val here = 16 ->
    match abind (cl_need here) cl_end (b_w bx) with
    | ARun true w' => exists R1 M1 pc1, msteps DPImg.psegs (mkst R (zw cl_C) M s6p_rom) (mkst R1 (zw pc1) M1 s6p_rom)
        /\ ib_mframe v M M1
        /\ pc1 = (if is_have (w_s w') <? is_nlen (w_s w') + is_ndist (w_s w') then cl_H else cl_X)
        /\ IBMEM v (bset_w bx w') I0 M1 /\ IBFIX v R1 /\ IBVARS v w' R1 /\ getr R1 12 = zw (is_nlen (w_s w'))
        /\ getr R1 8 = zw (bc_S v + 160) /\ cell DPImg.psegs M1 (bc_sp v - IB_FRAME + 16) 8 AddrP.f_ib_out
        /\ clcells v (w_s w') M1
        /\ 0 <= ir_bits (w_r w') < 64 /\ 0 <= ir_hold (w_r w') < 2 ^ ir_bits (w_r w')
        /\ (forall j, 0 <= j < ir_have (w_r w') -> 0 <= arr_get (ic_input (w_c w')) (ir_next (w_r w') + j) < 256)
        /\ is_mode (w_s w') = is_mode (w_s (b_w bx))
    | ARun false w' => exists R1 M1, msteps DPImg.psegs (mkst R (zw cl_C) M s6p_rom) (mkst R1 (zw pcb_disp) M1 s6p_rom)
        /\ ib_mframe v M M1 /\ IBMEM v (bset_w bx w') I0 M1 /\ IBFIX v R1 /\ IBVARS v w' R1
        /\ getr R1 10 = zw (is_mode (w_s w'))
    | ALeave wl => exists R1 M1, msteps DPImg.psegs (mkst R (zw cl_C) M s6p_rom) (mkst R1 (zw pcb_leave) M1 s6p_rom)
        /\ ib_arm_post v (BOut bool (mkB (set_ret (null_in wl) Z_BUF_ERROR) (b_i bx) (b_o bx))) M R1 M1 pcb_leave
    | ARet _ _ => False
    end.
  Proof.
    intros bx I0 R M here HC Hv.
    destruct HC as (HM & HF & HV & G25 & C0 & Hb & Hh & Hin & CC & HI & Hm & Hn & Hz & Hlt
                    & (A & G12 & HA & HA2 & CA) & G24 & Hhe & Hcb & Hcbb).
    pose proof C as C'.
    destruct C' as [_ Csp _ CS CC0 _ _ DfS _ _ _ _ _ _ _ _ CI DIf _ _ _ _ _ _ OS _ NI DNf _ _ _ _ _].
    destruct Csp as (Csp1 & Csp2 & Csp3 & Csp4). destruct CS as (CS1 & CS2 & CS3).
    destruct CC0 as (CC1 & CC2 & CC3). destruct CI as (CI1 & CI2 & CI3). destruct NI as (NI1 & NI2 & NI3 & NI4).
    pose proof HM as HM'.
    destruct HM' as [_ _ _ _ _ _ _ Min Mnx (Hv0 & Hv1) _ _ _ _ Mfr MmF _ _ _ _ _].
    destruct Mfr as (_ & F120 & _).
    pose proof HF as (F2 & F26 & F22 & F9 & F23 & F3 & F4). pose proof HV as (V18 & V21 & V20 & V27 & V19).
    pose proof (IBFIXL_K v R HF) as HK.
    pose proof HI as (Hnl & Hnd & Hhv & _).
    unfold IB_FRAME in *.
    destruct (Z_le_gt_dec (code_bits here + 2) (ir_bits (w_r (b_w bx)))) as [Hgo|Hlow].
    - (* enough bits *)
      destruct (cl16_go M R A (ir_bits (w_r (b_w bx))) here G12 V21 G24 HA HA2 Hv ltac:(lia) CA) as (R1 & MS1 & R1_8 & FR1).
      assert (HK1 : IBFIXK v R1) by (unfold IBFIXK; rewrite !FR1 by reflexivity; exact HK).
      assert (HV1 : IBVARS v (b_w bx) R1) by (unfold IBVARS; cbv zeta; rewrite !FR1 by reflexivity; exact HV).
      pose proof (cl_r16_after bx I0 R1 M here (b_w bx) Hv (needbits_k_done 8 _ (b_w bx) Hgo) HM HK1 HV1
                    C0 ltac:(rewrite FR1 by reflexivity; exact G24)
                    Hhe Hcb ltac:(lia) Hh Hin CC Hnl Hnd ltac:(lia)) as P.
      revert P. destruct (abind (cl_need here) cl_end (b_w bx)) as [[|] w' | wl | rc w'];
        intros P; [| | destruct P | destruct P].
      + destruct P as (R2 & M2 & pc2 & MS2 & Rest). exists R2, M2, pc2.
        split; [exact (msteps_trans DPImg.psegs _ _ _ MS1 MS2) | exact Rest].
      + destruct P as (R2 & M2 & MS2 & Rest). exists R2, M2.
        split; [exact (msteps_trans DPImg.psegs _ _ _ MS1 MS2) | exact Rest].
    - destruct (Z.eq_dec (ir_have (w_r (b_w bx))) 0) as [H0|H1].
      + (* nothing unread: in() refuses *)
        assert (NB : NEEDBITS (code_bits here + 2) (b_w bx) = ALeave (b_w bx)) by (apply nb_leave; lia).
        assert (CN : abind (cl_need here) cl_end (b_w bx) = ALeave (b_w bx)).
        { unfold abind at 1. rewrite (need_leave here (b_w bx) (b_w bx) ltac:(lia) ltac:(rewrite Hv; exact NB)).
          reflexivity. }
        rewrite CN.
        rewrite H0 in V20.
        destruct (cl16_call M R (bc_sp v - 240) A (bc_CP v) (ir_bits (w_r (b_w bx))) here F2 G12 V21 V20 F22 G24 F120
                    ltac:(lia) ltac:(rewrite Zminus_mod, Csp3; reflexivity) HA HA2 ltac:(lia) ltac:(lia) Hv ltac:(lia)
                    ltac:(lia) CA)
          as (R1 & MS & R1_10 & R1_11 & R1_1 & R1_8 & R1_9 & FR1).
        assert (RET : ret_ok (zw cl_R16))
          by (unfold cl_R16, ret_ok, v_jalr, jalr_tgtZ; apply bv_eq; vm_compute; reflexivity).
        destruct (ib_null_post_s1 v C bool cl_R16 bx I0 R1 M RET
                    ltac:(intros M0 R0 H; destruct (cl16_ret_fail M0 R0 H) as (R0' & MS0 & _ & F0);
                          exists R0'; split; [exact MS0 | exact F0])
                    HM C0 ltac:(unfold IBFIXK; rewrite !FR1 by reflexivity; exact HK) H0
                    ltac:(rewrite FR1 by reflexivity; exact V19)
                    R1_10 ltac:(rewrite R1_11; f_equal; unfold IB_FRAME; lia) R1_1 Hn Hz)
          as (R' & M' & MS' & POST).
        exists R', M'. split; [exact (msteps_trans DPImg.psegs _ _ _ MS MS')|]. exact POST.
      + (* one byte off next *)
        destruct Hv1 as [Hv1|Hv1]; [contradiction|].
        assert (Hh31 : ir_have (w_r (b_w bx)) < 2 ^ 31) by (clear - Hv1 CI3 NI3; lia).
        assert (Hnx : 1 <= I0 + ir_next (w_r (b_w bx)) < 2 ^ 63 - 1) by (clear - Hv1 Hv0 H1 NI1 NI2 NI4 CI1 CI2; lia).
        assert (HnF : I0 + ir_next (w_r (b_w bx)) + 1 <= bc_sp v - 240 + 128
                      \/ bc_sp v - 240 + 136 <= I0 + ir_next (w_r (b_w bx)))
          by (clear - Hv1 Hv0 H1 DIf DNf; lia).
        pose proof (Min 0 ltac:(lia)) as Cby. cbv beta in Cby. rewrite Z.mul_0_r, !Z.add_0_r in Cby.
        pose proof (Hin 0 ltac:(lia)) as Hby. rewrite Z.add_0_r in Hby.
        set (w := b_w bx) in *. set (byte := arr_get (ic_input (w_c w)) (ir_next (w_r w))) in *.
        assert (Ph : ir_hold (w_r (pull1 w)) = ir_hold (w_r w) + byte * 2 ^ ir_bits (w_r w))
          by (apply tab_pull1_hold; fold byte; lia).
        assert (Pb : ir_bits (w_r (pull1 w)) = ir_bits (w_r w) + 8)
          by (unfold pull1; cbn [w_r wset_r ir_bits]; apply wrap32_id; lia).
        assert (Pv : ir_have (w_r (pull1 w)) = ir_have (w_r w) - 1)
          by (unfold pull1; cbn [w_r wset_r ir_have]; apply wrap32_id; lia).
        assert (Pin : forall j, 0 <= j < ir_have (w_r (pull1 w)) ->
                      0 <= arr_get (ic_input (w_c (pull1 w))) (ir_next (w_r (pull1 w)) + j) < 256).
        { intros j Hj. rewrite Pv in Hj. unfold pull1. cbn [w_c w_r wset_r ir_next].
          replace (ir_next (w_r w) + 1 + j) with (ir_next (w_r w) + (1 + j)) by lia. apply Hin. lia. }
        destruct (cl16_pull M R (bc_sp v - 240) A (ir_hold (w_r w)) (ir_bits (w_r w)) (ir_have (w_r w))
                    (I0 + ir_next (w_r w)) byte here F2 G12 V18 V21 V20 G24 ltac:(lia)
                    ltac:(rewrite Zminus_mod, Csp3; reflexivity) HA HA2 Hh Hv ltac:(lia) ltac:(lia) ltac:(lia)
                    Hnx Hby HnF CA Mnx Cby ltac:(intros x Hx; apply MmF; lia))
          as (R1 & MS1 & R1_18 & R1_21 & R1_9 & R1_20 & R1_8 & FR1).
        pose proof (ibmem_pull1 v C bx I0 M HM ltac:(fold w; lia)) as HM1. unfold IB_FRAME in HM1. fold w in HM1.
        assert (HK1 : IBFIXK v R1) by (unfold IBFIXK; rewrite !FR1 by reflexivity; exact HK).
        assert (HV1 : IBVARS v (pull1 w) R1).
        { unfold IBVARS. cbv zeta. rewrite Ph, Pb, Pv. split; [exact R1_18|]. split; [exact R1_21|].
          split; [exact R1_20|]. rewrite !FR1 by reflexivity. split; [exact V27 | exact V19]. }
        pose proof (pull1_lt (ir_hold (w_r w)) (ir_bits (w_r w)) byte Hh ltac:(lia) Hby) as L8.
        assert (Wo : forall a n x, 0 <= a -> a + Z.of_nat n <= 2 ^ 64 ->
                       (a + Z.of_nat n <= bc_sp v - 240 + 128 \/ bc_sp v - 240 + 136 <= a) ->
                       cell DPImg.psegs M a n x ->
                       cell DPImg.psegs (wbytes M (zw (bc_sp v - 240 + 128)) (Z_to_le_bytes 8 (I0 + ir_next (w_r w) + 1))) a n x).
        { intros a n x Ha0 Ha1 Ha Cx. apply cell_write_other; [exact Cx | ..]; rewrite ?length_Z_to_le_bytes; lia. }
        assert (CC1' : clcells v (w_s (pull1 w)) (wbytes M (zw (bc_sp v - 240 + 128)) (Z_to_le_bytes 8 (I0 + ir_next (w_r w) + 1)))).
        { destruct CC as (C132 & C136 & C140 & C104 & C120). unfold clcells. change (w_s (pull1 w)) with (w_s w).
          split; [apply Wo; [lia | cbn; lia | cbn; lia | exact C132]|].
          split; [apply Wo; [lia | cbn; lia | cbn; lia | exact C136]|].
          split; [apply Wo; [lia | cbn; lia | cbn; lia | exact C140]|].
          split; [apply Wo; [lia | cbn; lia | cbn; lia | exact C104]|].
          apply Wo; [lia | cbn; lia | cbn; lia | exact C120]. }
        pose proof (cl_r16_after (bset_w bx (pull1 w)) I0 R1 _ here w Hv
                      (nb_pull 7 (code_bits here + 2) w ltac:(lia) H1 ltac:(rewrite Pb; lia)) HM1 HK1 HV1
                      ltac:(unfold IB_FRAME; apply Wo; [lia | cbn; lia | cbn; lia | exact C0])
                      ltac:(rewrite FR1 by reflexivity; exact G24)
                      Hhe Hcb ltac:(cbn [b_w bset_w]; rewrite Pb; lia)
                      ltac:(cbn [b_w bset_w]; rewrite Ph, Pb; split; [first [ solve [ clear - Hh Hby L8; nia ] | nia ] | exact L8])   (*     (              , G05 help: the J6B twin's fix by             ,         ) *)
                      ltac:(cbn [b_w bset_w]; exact Pin) CC1' Hnl Hnd
                      ltac:(cbn [b_w bset_w]; change (w_s (pull1 w)) with (w_s w); lia)) as P.
        revert P. destruct (abind (cl_need here) cl_end w) as [[|] w' | wl | rc w'];
          intros P; [| | destruct P | destruct P].
        * destruct P as (R2 & M2 & pc2 & MS2 & MF2 & Rest). exists R2, M2, pc2.
          split; [exact (msteps_trans DPImg.psegs _ _ _ MS1 MS2)|].
          split; [eapply ib_mframe_trans; [| exact MF2]; apply ib_mframe_w; unfold IB_FRAME;
                  rewrite ?length_Z_to_le_bytes; lia|].
          destruct Rest as (Epc & HM2 & Rest). split; [exact Epc|].
          split; [destruct bx; exact HM2 | exact Rest].
        * destruct P as (R2 & M2 & MS2 & MF2 & HM2 & Rest). exists R2, M2.
          split; [exact (msteps_trans DPImg.psegs _ _ _ MS1 MS2)|].
          split; [eapply ib_mframe_trans; [| exact MF2]; apply ib_mframe_w; unfold IB_FRAME;
                  rewrite ?length_Z_to_le_bytes; lia|].
          split; [destruct bx; exact HM2 | exact Rest].
  Qed.
End ClR16.
