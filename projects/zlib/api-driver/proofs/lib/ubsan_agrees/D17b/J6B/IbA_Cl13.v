(* E24b, IbA_Cl13 (       ): CODELENS's repeat code 17 over the relation: NEEDBITS(here.bits + 3) with at most one
   byte (or in() refusing), then DROPBITS / BITS(3) / DROPBITS (cl17_fin) and the shared end (cl_tail_rel). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InfBack InflateInvDec
  InfBackClinv.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U Require Import Segs6u.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U Require Import InflRod6.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6B Require Import IbCtx6 IbLib6 IbPull6 IbMem6 IbA_Stored3 IbA_Cl1 IbA_Cl2
  IbA_Cl3 IbA_ClM IbA_Cl9 IbA_Cl12.
Import ListNotations.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*     (G06):         's step 1 *)
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

(** a repeat's BITS(n) after DROPBITS(here.bits) *)
Lemma rep_b_eq : forall here n w, 0 <= ir_hold (w_r w) -> 0 <= code_bits here -> 0 <= n <= 32 ->
  rep_b here n w = (ir_hold (w_r w) / 2 ^ code_bits here) mod 2 ^ n.
Proof.
  intros here n w Hh Hb Hn. unfold rep_b, dropw. cbn [w_r wset_r ir_hold irset_bits irset_hold].
  rewrite Z.shiftr_div_pow2 by lia. apply BITSv_mod; [apply Z.div_pos; [lia | apply Z.pow_pos_nonneg; lia] | lia].
Qed.
Lemma rep_w_hold : forall here n w, 0 <= code_bits here -> 0 <= n ->
  ir_hold (w_r (rep_w here n w)) = ir_hold (w_r w) / 2 ^ code_bits here / 2 ^ n.
Proof.
  intros here n w Hb Hn. unfold rep_w, dropw. cbn [w_r wset_r ir_hold irset_bits irset_hold].
  rewrite !Z.shiftr_div_pow2 by lia. reflexivity.
Qed.
Lemma rep_w_bits : forall here n w, 0 <= code_bits here -> 0 <= n -> code_bits here + n <= ir_bits (w_r w) < 2 ^ 31 ->
  ir_bits (w_r (rep_w here n w)) = ir_bits (w_r w) - code_bits here - n.
Proof.
  intros here n w Hb Hn Hr. unfold rep_w, dropw. cbn [w_r wset_r ir_bits irset_bits irset_hold].
  rewrite (wrap32_id (ir_bits (w_r w) - code_bits here)) by lia. apply wrap32_id. lia.
Qed.

Section ClR17.
  Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec.FPState}.
  Variable v : ibcv.
  Hypothesis C : ibctx v.

  (** from NEEDBITS's end (model w2 at bx) to the end of the trip *)
  Lemma cl_r17_after : forall (bx : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte) (here : Z),
    IBMEM v bx I0 M -> IBFIX v R -> IBVARS v (b_w bx) R ->
    getr R 18 = zw (code_bits here) -> getr R 27 = zw (here / 2 ^ 8) ->
    0 <= here < 2 ^ 32 -> 1 <= code_bits here <= 7 -> code_bits here + 3 <= ir_bits (w_r (b_w bx)) < 64 ->
    0 <= ir_hold (w_r (b_w bx)) < 2 ^ ir_bits (w_r (b_w bx)) ->
    (forall j, 0 <= j < ir_have (w_r (b_w bx)) ->
               0 <= arr_get (ic_input (w_c (b_w bx))) (ir_next (w_r (b_w bx)) + j) < 256) ->
    clcells v (w_s (b_w bx)) M ->
    257 <= is_nlen (w_s (b_w bx)) <= 286 -> 1 <= is_ndist (w_s (b_w bx)) <= 30 ->
    0 <= is_have (w_s (b_w bx)) < is_nlen (w_s (b_w bx)) + is_ndist (w_s (b_w bx)) ->
    match cl_end (Some (0, 3 + rep_b here 3 (b_w bx))) (rep_w here 3 (b_w bx)) with
    | ARun true w' => exists R1 M1 pc1, msteps s6u_segs (mkst R (zw cl_E17) M s6u_rom) (mkst R1 (zw pc1) M1 s6u_rom)
        /\ ib_mframe v M M1
        /\ pc1 = (if is_have (w_s w') <? is_nlen (w_s w') + is_ndist (w_s w') then cl_H else cl_X)
        /\ IBMEM v (bset_w bx w') I0 M1 /\ IBFIX v R1 /\ IBVARS v w' R1 /\ getr R1 12 = zw (is_nlen (w_s w'))
        /\ clcells v (w_s w') M1
        /\ 0 <= ir_bits (w_r w') < 64 /\ 0 <= ir_hold (w_r w') < 2 ^ ir_bits (w_r w')
        /\ (forall j, 0 <= j < ir_have (w_r w') -> 0 <= arr_get (ic_input (w_c w')) (ir_next (w_r w') + j) < 256)
        /\ is_mode (w_s w') = is_mode (w_s (b_w bx))
    | ARun false w' => exists R1 M1, msteps s6u_segs (mkst R (zw cl_E17) M s6u_rom) (mkst R1 (zw pcb_disp) M1 s6u_rom)
        /\ ib_mframe v M M1 /\ IBMEM v (bset_w bx w') I0 M1 /\ IBFIX v R1 /\ IBVARS v w' R1
        /\ getr R1 11 = zw (is_mode (w_s w'))
    | _ => False
    end.
  Proof.
    intros bx I0 R M here HM HF HV G18 G25 Hhe Hcb Hb Hh Hin CC Hnl Hnd Hhv.
    pose proof HV as (V8 & V24 & V10 & V27 & V19).
    assert (H64 : 0 <= ir_hold (w_r (b_w bx)) < 2 ^ 64).
    { split; [lia|]. eapply Z.lt_le_trans; [apply Hh|]. apply Z.pow_le_mono_r; lia. }
    destruct (cl17_fin M R (ir_hold (w_r (b_w bx))) (ir_bits (w_r (b_w bx))) here V8 V24 G18 G25 H64 Hhe Hb)
      as (R1 & MS1 & R1_13 & R1_14 & R1_8 & R1_24 & FR1).
    rewrite <- (rep_b_eq here 3 (b_w bx)) in R1_14 by lia.
    rewrite <- (rep_w_hold here 3 (b_w bx)) in R1_8 by lia.
    rewrite <- (rep_w_bits here 3 (b_w bx)) in R1_24 by lia.
    assert (Rb : 0 <= rep_b here 3 (b_w bx) < 8)
      by (rewrite rep_b_eq by lia; change 8 with (2 ^ 3); apply Z.mod_pos_bound; lia).
    assert (HM3 : IBMEM v (bset_w bx (rep_w here 3 (b_w bx))) I0 M)
      by (apply (ibmem_same v bx I0 M _ HM); try reflexivity; repeat split).
    assert (HF1 : IBFIX v R1) by (unfold IBFIX; rewrite !FR1 by reflexivity; exact HF).
    assert (HV3 : IBVARS v (rep_w here 3 (b_w bx)) R1).
    { unfold IBVARS. cbv zeta. split; [exact R1_8|]. split; [exact R1_24|]. rewrite !FR1 by reflexivity.
      split; [exact V10|]. split; [exact V27 | exact V19]. }
    pose proof (cl_tail_rel v C (bset_w bx (rep_w here 3 (b_w bx))) I0 R1 M 0 (3 + rep_b here 3 (b_w bx)) HM3 HF1 HV3
                  R1_13 R1_14 ltac:(lia) ltac:(lia) CC Hnl Hnd Hhv) as P.
    cbv zeta in P. cbn [b_w bset_w] in P.
    revert P. destruct (cl_end (Some (0, 3 + rep_b here 3 (b_w bx))) (rep_w here 3 (b_w bx))) as [[|] w' | wl | rc w'];
      intros P; [| | destruct P | destruct P].
    - destruct P as (R2 & M2 & pc2 & MS2 & MF2 & Epc & HM2 & HF2 & HV2 & G12 & CC2 & Er & Ec & Em).
      exists R2, M2, pc2. split; [exact (msteps_trans s6u_segs _ _ _ MS1 MS2)|].
      split; [exact MF2|]. split; [exact Epc|]. split; [exact HM2|]. split; [exact HF2|]. split; [exact HV2|].
      split; [exact G12|]. split; [exact CC2|].
      rewrite Er, Ec. rewrite (rep_w_bits here 3 (b_w bx)) by lia. rewrite (rep_w_hold here 3 (b_w bx)) by lia.
      split; [lia|].
      split.
      { split; [apply Z.div_pos; [apply Z.div_pos; [lia | apply Z.pow_pos_nonneg; lia] | apply Z.pow_pos_nonneg; lia]|].
        apply shiftr_lt_pow2; [| lia].
        split; [apply Z.div_pos; [lia | apply Z.pow_pos_nonneg; lia] | apply shiftr_lt_pow2; lia]. }
      split; [exact Hin | rewrite Em; reflexivity].
    - destruct P as (R2 & M2 & MS2 & MF2 & HM2 & HF2 & HV2 & G11).
      exists R2, M2. split; [exact (msteps_trans s6u_segs _ _ _ MS1 MS2)|].
      split; [exact MF2|]. split; [exact HM2|]. split; [exact HF2|]. split; [exact HV2 | exact G11].
  Qed.

  (** repeat code 17 from here: NEEDBITS (at most one byte, or in() refusing), then the end *)
  Lemma cl_r17_rel : forall (bx : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte) (here : Z),
    clc v bx I0 R M here -> code_val here = 17 ->
    match abind (cl_need here) cl_end (b_w bx) with
    | ARun true w' => exists R1 M1 pc1, msteps s6u_segs (mkst R (zw cl_C) M s6u_rom) (mkst R1 (zw pc1) M1 s6u_rom)
        /\ ib_mframe v M M1
        /\ pc1 = (if is_have (w_s w') <? is_nlen (w_s w') + is_ndist (w_s w') then cl_H else cl_X)
        /\ IBMEM v (bset_w bx w') I0 M1 /\ IBFIX v R1 /\ IBVARS v w' R1 /\ getr R1 12 = zw (is_nlen (w_s w'))
        /\ clcells v (w_s w') M1
        /\ 0 <= ir_bits (w_r w') < 64 /\ 0 <= ir_hold (w_r w') < 2 ^ ir_bits (w_r w')
        /\ (forall j, 0 <= j < ir_have (w_r w') -> 0 <= arr_get (ic_input (w_c w')) (ir_next (w_r w') + j) < 256)
        /\ is_mode (w_s w') = is_mode (w_s (b_w bx))
    | ARun false w' => exists R1 M1, msteps s6u_segs (mkst R (zw cl_C) M s6u_rom) (mkst R1 (zw pcb_disp) M1 s6u_rom)
        /\ ib_mframe v M M1 /\ IBMEM v (bset_w bx w') I0 M1 /\ IBFIX v R1 /\ IBVARS v w' R1
        /\ getr R1 11 = zw (is_mode (w_s w'))
    | ALeave wl => exists R1 M1, msteps s6u_segs (mkst R (zw cl_C) M s6u_rom) (mkst R1 (zw pcb_leave) M1 s6u_rom)
        /\ ib_arm_post v (BOut bool (mkB (set_ret (null_in wl) Z_BUF_ERROR) (b_i bx) (b_o bx))) M R1 M1 pcb_leave
    | ARet _ _ => False
    end.
  Proof.
    intros bx I0 R M here HC Hv.
    destruct HC as (HM & HF & HV & Hb & Hh & Hin & CC & HI & Hm & Hn & Hz & Hlt & G12 & G25 & G18 & G23 & Hhe & Hcb & Hcbb).
    pose proof C as C'.
    destruct C' as [_ Csp _ CS CC0 _ _ DfS _ _ _ _ _ _ _ _ CI DIf _ _ _ _ _ _ OS _ NI DNf _ _ _ _ _].
    destruct Csp as (Csp1 & Csp2 & Csp3 & Csp4). destruct CS as (CS1 & CS2 & CS3).
    destruct CC0 as (CC1 & CC2 & CC3). destruct CI as (CI1 & CI2 & CI3). destruct NI as (NI1 & NI2 & NI3 & NI4).
    pose proof HM as HM'.
    destruct HM' as [_ _ _ _ _ _ _ Min Mnx (Hv0 & Hv1) _ _ _ _ Mfr MmF _ _ _ _ _].
    destruct Mfr as (_ & F136 & _).
    pose proof HF as (F2 & F26 & F21 & F9 & F3 & F4). pose proof HV as (V8 & V24 & V10 & V27 & V19).
    pose proof HI as (Hnl & Hnd & Hhv & _).
    unfold IB_FRAME in *.
    unfold abind at 1.
    destruct (Z_le_gt_dec (code_bits here + 3) (ir_bits (w_r (b_w bx)))) as [Hgo|Hlow].
    - (* enough bits *)
      rewrite (need17 here (b_w bx) (b_w bx) Hv (needbits_k_done 8 _ (b_w bx) Hgo)).
      destruct (cl17_go M R (ir_bits (w_r (b_w bx))) here V24 G12 G18 Hb Hhe Hv Hgo) as (R1 & MS1 & R1_20 & FR1).
      assert (HF1 : IBFIX v R1) by (unfold IBFIX; rewrite !FR1 by reflexivity; exact HF).
      assert (HV1 : IBVARS v (b_w bx) R1) by (unfold IBVARS; cbv zeta; rewrite !FR1 by reflexivity; exact HV).
      pose proof (cl_r17_after bx I0 R1 M here HM HF1 HV1 ltac:(rewrite FR1 by reflexivity; exact G18)
                    ltac:(rewrite FR1 by reflexivity; exact G25) Hhe Hcb ltac:(lia) Hh Hin CC Hnl Hnd ltac:(lia)) as P.
      cbv beta iota.
      revert P. destruct (cl_end (Some (0, 3 + rep_b here 3 (b_w bx))) (rep_w here 3 (b_w bx))) as [[|] w' | wl | rc w'];
        intros P; [| | destruct P | destruct P].
      + destruct P as (R2 & M2 & pc2 & MS2 & Rest). exists R2, M2, pc2.
        split; [exact (msteps_trans s6u_segs _ _ _ MS1 MS2) | exact Rest].
      + destruct P as (R2 & M2 & MS2 & Rest). exists R2, M2.
        split; [exact (msteps_trans s6u_segs _ _ _ MS1 MS2) | exact Rest].
    - destruct (Z.eq_dec (ir_have (w_r (b_w bx))) 0) as [H0|H1].
      + (* nothing unread: in() refuses *)
        assert (NB : NEEDBITS (code_bits here + 3) (b_w bx) = ALeave (b_w bx)) by (apply nb_leave; lia).
        assert (CN : cl_need here (b_w bx) = ALeave (b_w bx)).
        { apply need_leave; [lia|]. rewrite Hv. exact NB. }
        rewrite CN.
        rewrite H0 in V10.
        destruct (cl17_call M R (bc_sp v - 256) (bc_CP v) (ir_bits (w_r (b_w bx))) here F2 V24 V10 F21 G12 G18
                    ltac:(lia) ltac:(rewrite Zminus_mod, Csp3; reflexivity) ltac:(lia) ltac:(lia) Hhe Hv ltac:(lia)
                    ltac:(lia) F136)
          as (R1 & MS & R1_10 & R1_11 & R1_1 & R1_20 & FR1).
        assert (RET : ret_ok (zw cl_R17))
          by (unfold cl_R17, ret_ok, v_jalr, jalr_tgtZ; apply bv_eq; vm_compute; reflexivity).
        destruct (ib_null_post v C bool cl_R17 bx I0 R1 M RET cl17_ret_fail HM
                    ltac:(unfold IBFIX; rewrite !FR1 by reflexivity; exact HF) H0
                    ltac:(rewrite FR1 by reflexivity; exact V27) ltac:(rewrite FR1 by reflexivity; exact V19)
                    R1_10 ltac:(rewrite R1_11; f_equal; unfold IB_FRAME; lia) R1_1 Hn Hz)
          as (R' & M' & MS' & POST).
        exists R', M'. split; [exact (msteps_trans s6u_segs _ _ _ MS MS')|]. exact POST.
      + (* one byte off next *)
        destruct Hv1 as [Hv1|Hv1]; [contradiction|].
        assert (Hh31 : ir_have (w_r (b_w bx)) < 2 ^ 31) by (clear - Hv1 CI3 NI3; lia).
        assert (Hnx : 1 <= I0 + ir_next (w_r (b_w bx)) < 2 ^ 63 - 1) by (clear - Hv1 Hv0 H1 NI1 NI2 NI4 CI1 CI2; lia).
        assert (HnF : I0 + ir_next (w_r (b_w bx)) + 1 <= bc_sp v - 256 \/ bc_sp v - 256 + 256 <= I0 + ir_next (w_r (b_w bx)))
          by (clear - Hv1 Hv0 H1 DIf DNf; lia).
        pose proof (Min 0 ltac:(lia)) as Cby. cbv beta in Cby. rewrite Z.mul_0_r, !Z.add_0_r in Cby.
        pose proof (Hin 0 ltac:(lia)) as Hby. rewrite Z.add_0_r in Hby.
        set (w := b_w bx) in *. set (byte := arr_get (ic_input (w_c w)) (ir_next (w_r w))) in *.
        assert (Ph : ir_hold (w_r (pull1 w)) = ir_hold (w_r w) + byte * 2 ^ ir_bits (w_r w))
          by (apply pull1_hold; fold byte; lia).
        assert (Pb : ir_bits (w_r (pull1 w)) = ir_bits (w_r w) + 8)
          by (unfold pull1; cbn [w_r wset_r ir_bits]; apply wrap32_id; lia).
        assert (Pv : ir_have (w_r (pull1 w)) = ir_have (w_r w) - 1)
          by (unfold pull1; cbn [w_r wset_r ir_have]; apply wrap32_id; lia).
        assert (Pin : forall j, 0 <= j < ir_have (w_r (pull1 w)) ->
                      0 <= arr_get (ic_input (w_c (pull1 w))) (ir_next (w_r (pull1 w)) + j) < 256).
        { intros j Hj. rewrite Pv in Hj. unfold pull1. cbn [w_c w_r wset_r ir_next].
          replace (ir_next (w_r w) + 1 + j) with (ir_next (w_r w) + (1 + j)) by lia. apply Hin. lia. }
        rewrite (need17 here w (pull1 w) Hv (nb_pull 7 (code_bits here + 3) w ltac:(lia) H1 ltac:(rewrite Pb; lia))).
        destruct (cl17_pull M R (bc_sp v - 256) (ir_hold (w_r w)) (ir_bits (w_r w)) (ir_have (w_r w))
                    (I0 + ir_next (w_r w)) byte here F2 V8 V24 G23 V10 F9 G12 G18 ltac:(lia)
                    ltac:(rewrite Zminus_mod, Csp3; reflexivity) Hh ltac:(lia) Hhe Hv ltac:(lia) ltac:(lia) ltac:(lia)
                    Hnx Hby HnF Mnx Cby ltac:(intros x Hx; apply MmF; lia))
          as (R1 & MS1 & R1_8 & R1_24 & R1_23 & R1_10 & R1_20 & FR1).
        pose proof (ibmem_pull1 v C bx I0 M HM ltac:(fold w; lia)) as HM1. unfold IB_FRAME in HM1. fold w in HM1.
        assert (HF1 : IBFIX v R1) by (unfold IBFIX; rewrite !FR1 by reflexivity; exact HF).
        assert (HV1 : IBVARS v (pull1 w) R1).
        { unfold IBVARS. cbv zeta. rewrite Ph, Pb, Pv. split; [exact R1_8|]. split; [exact R1_24|].
          split; [exact R1_10|]. rewrite !FR1 by reflexivity. split; [exact V27 | exact V19]. }
        pose proof (pull1_lt (ir_hold (w_r w)) (ir_bits (w_r w)) byte Hh ltac:(lia) Hby) as L8.
        assert (CC1' : clcells v (w_s (pull1 w)) (wbytes M (zw (bc_sp v - 256 + 144)) (Z_to_le_bytes 8 (I0 + ir_next (w_r w) + 1)))).
        { destruct CC as (C132 & C136 & C140 & C104 & C120). unfold clcells. change (w_s (pull1 w)) with (w_s w).
          split; [apply cell_write_other; [exact C132 | ..]; rewrite ?length_Z_to_le_bytes; lia|].
          split; [apply cell_write_other; [exact C136 | ..]; rewrite ?length_Z_to_le_bytes; lia|].
          split; [apply cell_write_other; [exact C140 | ..]; rewrite ?length_Z_to_le_bytes; lia|].
          split; [apply cell_write_other; [exact C104 | ..]; rewrite ?length_Z_to_le_bytes; lia|].
          apply cell_write_other; [exact C120 | ..]; rewrite ?length_Z_to_le_bytes; lia. }
        pose proof (cl_r17_after (bset_w bx (pull1 w)) I0 R1 _ here HM1 HF1 HV1
                      ltac:(rewrite FR1 by reflexivity; exact G18) ltac:(rewrite FR1 by reflexivity; exact G25)
                      Hhe Hcb ltac:(cbn [b_w bset_w]; rewrite Pb; lia)
                      ltac:(cbn [b_w bset_w]; rewrite Ph, Pb; split; [first [ solve [ clear - Hh Hby L8; nia ] | nia ] | exact L8])                  
                      ltac:(cbn [b_w bset_w]; exact Pin) CC1' Hnl Hnd
                      ltac:(cbn [b_w bset_w]; change (w_s (pull1 w)) with (w_s w); lia)) as P.
        cbn [b_w bset_w] in P. cbv beta iota.
        revert P. destruct (cl_end (Some (0, 3 + rep_b here 3 (pull1 w))) (rep_w here 3 (pull1 w))) as [[|] w' | wl | rc w'];
          intros P; [| | destruct P | destruct P].
        * destruct P as (R2 & M2 & pc2 & MS2 & MF2 & Rest). exists R2, M2, pc2.
          split; [exact (msteps_trans s6u_segs _ _ _ MS1 MS2)|].
          split; [eapply ib_mframe_trans; [| exact MF2]; apply ib_mframe_w; unfold IB_FRAME;
                  rewrite ?length_Z_to_le_bytes; lia|].
          destruct Rest as (Epc & HM2 & Rest). split; [exact Epc|].
          split; [destruct bx; exact HM2 | exact Rest].
        * destruct P as (R2 & M2 & MS2 & MF2 & HM2 & Rest). exists R2, M2.
          split; [exact (msteps_trans s6u_segs _ _ _ MS1 MS2)|].
          split; [eapply ib_mframe_trans; [| exact MF2]; apply ib_mframe_w; unfold IB_FRAME;
                  rewrite ?length_Z_to_le_bytes; lia|].
          split; [destruct bx; exact HM2 | exact Rest].
  Qed.
End ClR17.
