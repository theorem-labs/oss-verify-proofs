(*         (ZIB_A DIST,           ;          , g-residue's cut       ): LEN's length / distance part on the dsl ASan
   image, whole (the twin of                 ): g-residue's IbA_LenSa.dist_arm_stmtA, from the symbol's end ls_E on a
   length code, lift (back_dist_am op) against the machine: MATCH's head dist_M with IbA_DistSa.dkc_pre when the
   distance is good, the dispatch with mode = BAD for an invalid distance code or one too far back, inf_leave for a dry
   input. The pieces: g-residue's IbA_LenExt3a.ds_lxA (the length's extra bits, to dist_S) and IbA_DistSym7a.ds_sym
   (the distance symbol, to ds_E), then my IbA_DistFar2a.ds_badA (an invalid code), IbA_DistExt3a.ds_offA (the
   offset's extra bits, to dist_F) and IbA_DistFar2a.df_armA (the check). The model side is P's (J6BP/IbA_Dist0p). NEW.
   zlib 1.4 (G, subagent of           ,           ): dist_entryA is unit-d's 1.4 form (IBFIXL, IBVARS3S, s4 = the
   shadow address of state->length, the frame cells 392 / 240 / 296); ds_lxA's post at dist_S gives IBFIX, s8 = S +
   140, s4 and the cells 344 (&extra's shadow address), 296 (put) and 392 (left), which ds_sym, ds_offA, ds_badA and
   df_armA take; put's cell reaches MATCH's head (dkc_pre's dkc_f296) through the symbol's agree_out and ds_offA's
   dsF_post. put's bound for ds_lxA comes from dist_factsA. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InfBack InflateGarbBase InflateInv InflateInvTab.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a ShadowE1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6BP Require Import IbPull6p IbA_LenSym0p IbA_LenTabp IbA_Dist0p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a IbLib6a IbMem6a IbIn6a IbFp6a IbA_Sto6a IbA_DistPre IbA_LenSym2a IbA_LenExt1a IbA_LenExt3a IbA_DistSym1a IbA_DistSym2a IbA_DistSym7a IbA_DistExt1a IbA_DistExt3a IbA_DistFar1a IbA_DistFar2a IbA_DistSa IbA_LenSa.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

(* op & 64 is 0 or 64 (J6BP/IbA_Dist13p's) *)
Lemma land64_cases_a : forall x, Z.land x 64 = 0 \/ Z.land x 64 = 64.
Proof.
  intros x. destruct (Z.testbit x 6) eqn:T; [right | left]; apply Z.bits_inj'; intros n Hn; rewrite Z.land_spec.
  - destruct (Z.eq_dec n 6) as [->|N]; [rewrite T; reflexivity|].
    change 64 with (2 ^ 6). rewrite Z.pow2_bits_false by lia. apply andb_false_r.
  - rewrite Z.bits_0. destruct (Z.eq_dec n 6) as [->|N]; [rewrite T; reflexivity|].
    change 64 with (2 ^ 6). rewrite Z.pow2_bits_false by lia. apply andb_false_r.
Qed.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.
Section All.
  Variable v : ibcv.
  Hypothesis C : ibctx v.
  Variable RNG : footprint.
  Hypothesis FP : IBFP v RNG.
  Local Abbreviation S := (bc_S v). Local Abbreviation FA := (fa_of (bc_sp v)).
  Local Abbreviation NF := (bc_NF v). Local Abbreviation CP := (bc_CP v).

  (* the distance half keeps the facts of dist_factsA that are not about the input's bits (P's dist_facts_w) *)
  Lemma dist_factsA_w : forall (b : ibst) (w' : iw), dist_factsA v b ->
    is_window (w_s w') = is_window (w_s (b_w b)) -> ir_put (w_r w') = ir_put (w_r (b_w b)) ->
    ir_left (w_r w') = ir_left (w_r (b_w b)) -> is_wsize (w_s w') = is_wsize (w_s (b_w b)) ->
    is_whave (w_s w') = is_whave (w_s (b_w b)) ->
    (forall j, 0 <= j < ir_have (w_r w') -> 0 <= arr_get (ic_input (w_c w')) (ir_next (w_r w') + j) < 256) ->
    0 <= ir_hold (w_r w') < 2 ^ ir_bits (w_r w') -> 0 <= ir_bits (w_r w') < 64 ->
    dist_factsA v (bset_w b w').
  Proof.
    intros b w' DF Ewin Ep El Ews Ewh Hin Hh Hb.
    destruct DF as [Din Dh Db Dwl Dwb Dput Dleft Dpl Dws Dwh Dnil Dlen Dout Dcalls].
    constructor; cbn [b_w b_i b_o bset_w].
    - exact Hin.
    - exact Hh.
    - exact Hb.
    - rewrite Ewin. exact Dwl.
    - rewrite Ewin. exact Dwb.
    - rewrite Ep. exact Dput.
    - rewrite El. exact Dleft.
    - rewrite Ep, El, Ews. exact Dpl.
    - rewrite Ews. exact Dws.
    - rewrite Ewh, Ews. exact Dwh.
    - exact Dnil.
    - exact Dlen.
    - exact Dout.
    - exact Dcalls.
  Qed.

  Lemma dist_armA : dist_arm_stmtA v RNG.
  Proof using C FP.
    unfold dist_arm_stmtA. intros b I0 R M here dext DE.
    destruct DE as (HM & HF & HV & Hm & G25 & G10 & G22 & G20 & TL & NL & Hop0 & H32 & H64 & Elen & Clen0 & C400
                    & C240 & C296 & T & Hext & Hcofs & DF).
    pose proof DF as DF'.
    destruct DF' as [Din Dh Db Dwl Dwb Dput Dleft Dpl Dws Dwh Dnil Dlen Dout Dcalls].
    destruct (term_ok_LENS 15 here TL) as (_ & [(O0 & _) | [(O16 & V3 & VX & O21) | (O64 & _)]]);
      [exfalso; exact (Hop0 O0) | | exfalso; exact (O64 H64)].
    remember (code_op here) as op eqn:Eop.
    rewrite Z.shiftl_1_l in VX.
    assert (Clen : cell s6a_segs M (S + 108) 4 (is_length (w_s (b_w b)))) by (rewrite Elen; exact Clen0).
    rewrite <- Elen in V3, VX.
    pose proof (Dws) as (Hws1 & Hws2).
    (* a leave anywhere: lift answers null_in with Z_BUF_ERROR *)
    assert (LV : forall w1 R1 M1, back_dist_am op (b_w b) = ALeave w1 ->
                 mstepsF s6a_segs RNG (mkst R (zw ls_E) M s6a_rom) (mkst R1 (zw pcb_leave) M1 s6a_rom) ->
                 lxA_leave_post v b w1 M R1 M1 ->
                 exists R' M' pc', mstepsF s6a_segs RNG (mkst R (zw ls_E) M s6a_rom) (mkst R' (zw pc') M' s6a_rom)
                   /\ match lift ZArmsGen.ib_in (back_dist_am op) b with
                      | BOk _ true b' => pc' = dist_M /\ ib_mframe v M M' /\ exists I0', dkc_pre v b' I0' R' M'
                      | BOk _ false b' => ib_arm_post v (BOk unit tt b') M R' M' pc'
                      | BOut _ b' => ib_arm_post v (BOut unit b') M R' M' pc'
                      end).
    { intros w1 R1 M1 E MS P. exists R1, M1, pcb_leave. split; [exact MS|].
      rewrite (lift_ex_leave (back_dist_am op) b w1 Dnil E).
      destruct P as (P1 & P2 & P3 & P4 & P5 & P6 & P7). unfold ib_arm_post. cbn [b_w].
      split; [exact P1|]. split; [reflexivity|].
      split; [exists 0, (ir_put (w_r (set_ret (null_in w1) Z_BUF_ERROR)));
              exact (eq_rect_r (fun x => IBMEM v x 0 M1) P2 (bput_id _))|].
      split; [exact P3|]. split; [exact P4|]. split; [exact P5|]. split; [exact P6 | exact P7]. }
    (* a BAD exit: lift answers false *)
    assert (BD : forall w4 R1 M1, back_dist_am op (b_w b) = ARun false w4 ->
                 mstepsF s6a_segs RNG (mkst R (zw ls_E) M s6a_rom) (mkst R1 (zw pcb_disp) M1 s6a_rom) ->
                 ib_arm_post v (BOk unit tt (bset_w b w4)) M R1 M1 pcb_disp ->
                 exists R' M' pc', mstepsF s6a_segs RNG (mkst R (zw ls_E) M s6a_rom) (mkst R' (zw pc') M' s6a_rom)
                   /\ match lift ZArmsGen.ib_in (back_dist_am op) b with
                      | BOk _ true b' => pc' = dist_M /\ ib_mframe v M M' /\ exists I0', dkc_pre v b' I0' R' M'
                      | BOk _ false b' => ib_arm_post v (BOk unit tt b') M R' M' pc'
                      | BOut _ b' => ib_arm_post v (BOut unit b') M R' M' pc'
                      end).
    { intros w4 R1 M1 E MS P. exists R1, M1, pcb_disp. split; [exact MS|].
      rewrite (lift_run (back_dist_am op) b false w4 E). exact P. }
    (* the length's extra bits *)
    destruct (ds_lxA v C RNG FP b I0 R M op HM HF HV G10 G20 Clen C296 ltac:(lia) C400 ltac:(lia) H32 H64 V3
                ltac:(lia) Dh Db Din Dnil Dlen)
      as [(w2 & R2 & M2 & E2 & MS2 & P2) | (w2 & R2 & M2 & E2 & MS2 & P2)].
    2:{ apply (LV w2 R2 M2); [rewrite dist_A; exact (abind_leave' _ _ _ _ E2) | exact MS2 | exact P2]. }
    destruct P2 as (MF2 & HM2 & HF2 & HV2 & R25_2 & R24_2 & R19_2 & R20_2 & AO2 & Cl2 & C344s_2 & C296_2 & C392_2
                    & Ec2 & Ep2 & El2 & Em2 & Ews2 & Ewh2 & Ewin2
                    & Edc2 & Edb2 & Eco2 & Hlen2 & Hh2 & Hb2 & Hin2).
    assert (Erest : back_dist_am op (b_w b) = dist_rest w2)
      by (rewrite dist_A; exact (abind_run' _ _ _ _ _ E2)).
    assert (AOc2 : forall a n vv, cell s6a_segs M a n vv -> 0 <= a -> a + Z.of_nat n <= 2 ^ 64 ->
                   (a + Z.of_nat n <= S + 108 \/ S + 112 <= a) -> (a + Z.of_nat n <= S + 116 \/ S + 120 <= a) ->
                   (a + Z.of_nat n <= FA + 344 \/ FA + 352 <= a) -> (a + Z.of_nat n <= NF + 32 \/ NF + 40 <= a) ->
                   cell s6a_segs M2 a n vv).
    { intros a n vv Hc H1 H2 H3 H4 H5 H6. eapply cell_agree_out; [exact AO2 | | lia | lia | exact Hc].
      intros y Hy Hin'. cbn [in_franges] in Hin'. lia. }
    pose proof (bx_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (bx_S v C) as (CS1 & CS2 & CS3).
    pose proof (bx_NF v C) as (CNF1 & CNF2 & CNF3).
    pose proof (bx_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & _).
    pose proof (fa_of_bounds (bc_sp v)) as (Fa1 & Fa2). pose proof (bx_d_fN v C) as DfN.
    unfold IB_SAVE, IB_NFR in *.
    assert (S47 : S + 7176 <= 2 ^ 47) by (clear - Am_S; unfold amem_rng, SHB, HIGHMEM_LO in Am_S; lia).
    assert (DSF : S + 7176 <= FA \/ FA + 472 <= S)
      by (assert (P : forall x, S <= x < S + 7176 -> ~ (FA <= x < FA + (bc_sp v - FA)))
            by (intros x Hx; pose proof (proj1 (proj2 (bx_d_sS v C x Hx))) as H; lia);
          pose proof (ptw_iv S 7176 FA (bc_sp v - FA) ltac:(lia) ltac:(lia) P); lia).
    assert (DNS : NF + 40 <= S \/ S + 7176 <= NF + 32)
      by (assert (P : forall x, S <= x < S + 7176 -> ~ (NF <= x < NF + 64))
            by (intros x Hx; exact (proj2 (proj2 (bx_d_sS v C x Hx))));
          pose proof (ptw_iv S 7176 NF 64 ltac:(lia) ltac:(lia) P); lia).
    assert (DNF : NF + 40 <= FA \/ FA + 472 <= NF + 32) by lia.
    (* the distance symbol *)
    destruct (ds_sym v C RNG FP (bset_w b w2) I0 R2 M2 dext HM2 (IBFIX_L v R2 HF2) HV2 R24_2 R20_2
                ltac:(cbn [b_w bset_w]; rewrite Em2; exact Hm) ltac:(cbn [b_w bset_w]; exact C392_2)
                ltac:(cbn [b_w bset_w]; rewrite El2; lia)
                ltac:(cbn [b_w bset_w]; rewrite Eco2, Edc2, Edb2; exact T)
                ltac:(cbn [b_w bset_w]; rewrite Edc2; exact Hext)
                ltac:(cbn [b_w bset_w]; rewrite Edc2; exact Hcofs)
                Hh2 Hb2 Hin2 Dnil Dlen)
      as [(w3 & R3 & M3 & E3 & MS3 & P3) | (h & w3 & R3 & M3 & E3 & MS3 & P3)].
    { apply (LV w3 R3 M3); [rewrite Erest; exact E3 | exact (mstepsF_trans s6a_segs RNG _ _ _ MS2 MS3) |].
      destruct P3 as (P1 & Pr). split; [eapply ib_mframe_trans; [exact MF2 | exact P1] | exact Pr]. }
    destruct P3 as (MF3 & AO3 & HM3 & HF3 & HV3 & G14 & G13 & G11 & G25_3 & G22_3 & G20_3 & C400_3 & Es3 & Ec3 & Ep3
                    & El3
                    & Hh3 & Hb3 & Hin3 & NL3 & TM3).
    cbn [b_w bset_w] in Es3, Ec3, Ep3, El3, E3.
    assert (AOc3 : forall a n vv, cell s6a_segs M2 a n vv -> 0 <= a -> a + Z.of_nat n <= 2 ^ 64 ->
                   (a + Z.of_nat n <= NF + 32 \/ NF + 40 <= a) -> cell s6a_segs M3 a n vv).
    { intros a n vv Hc H1 H2 H3. eapply cell_agree_out; [exact AO3 | | lia | lia | exact Hc].
      intros y Hy Hin'. cbn [in_franges] in Hin'. lia. }
    assert (Cl3 : cell s6a_segs M3 (S + 108) 4 (is_length (w_s w3))) by (rewrite Es3; apply AOc3; [exact Cl2 | lia | cbn; lia | lia]).
    assert (C176_3 : cell s6a_segs M3 (FA + 344) 8 ((S + 116) / 2 ^ 3 + 2147450880))
      by (apply AOc3; [exact C344s_2 | lia | cbn; lia | lia]).
    assert (C296_3 : cell s6a_segs M3 (FA + 296) 8 (bc_W v + ir_put (w_r w3)))
      by (rewrite Ep3; apply AOc3; [exact C296_2 | lia | cbn; lia | lia]).
    pose proof (code_op_range h) as Roph.
    destruct (land64_cases_a (code_op h)) as [L0|L64].
    - (* offset = val, the offset's extra bits *)
      destruct (term_ok_DISTS 15 h TM3) as (Bh & [(O16h & V1 & VXh & O29) | (O64h & _)]);
        [| exfalso; exact (O64h L0)].
      rewrite Z.shiftl_1_l in VXh.
      destruct (ds_offA v C RNG FP (bset_w (bset_w b w2) w3) I0 R3 M3 h HM3 HF3 HV3 G25_3 G22_3 G11 G13 G14 L0
                  ltac:(lia) V1 VXh Cl3 G20_3 C176_3 C400_3 C296_3 Hh3 Hb3 Hin3 Dnil Dlen)
        as [(w5 & R5 & M5 & E5 & MS5 & P5) | (w5 & R5 & M5 & E5 & MS5 & P5)].
      2:{ apply (LV w5 R5 M5); [rewrite Erest, E3, tail_x by exact L0; exact (abind_leave' _ _ _ _ E5)
                               | exact (mstepsF_trans s6a_segs RNG _ _ _ MS2 (mstepsF_trans s6a_segs RNG _ _ _ MS3 MS5)) |].
          destruct P5 as (P1 & Pr).
          split; [eapply ib_mframe_trans; [exact MF2 | eapply ib_mframe_trans; [exact MF3 | exact P1]] | exact Pr]. }
      destruct P5 as (MF5 & HM5 & HF5 & HV5 & G25_5 & G22_5 & G12_5 & Cl5 & Co5 & C336_5 & G20_5 & C296_5 & Ec5 & Ep5 & El5
                      & Em5
                      & Ews5 & Ewh5 & Ewin5 & Elen5 & Hoff5 & Hh5 & Hb5 & Hin5).
      cbn [b_w bset_w] in Ec5, Ep5, El5, Em5, Ews5, Ewh5, Ewin5, Elen5.
      assert (Erest5 : back_dist_am op (b_w b) = dist_check w5)
        by (rewrite Erest, E3, tail_x by exact L0; exact (abind_run' _ _ _ _ _ E5)).
      rewrite Es3 in Em5, Ews5, Ewh5, Ewin5, Elen5.
      pose proof (df_armA v C RNG FP (bset_w (bset_w (bset_w b w2) w3) w5) I0 R5 M5 HM5 HF5 HV5 G25_5 G22_5 G12_5
                    ltac:(cbn [b_w bset_w]; rewrite Em5, Em2; exact Hm) Cl5 Co5 C336_5 G20_5 C296_5
                    ltac:(cbn [b_w bset_w]; rewrite Elen5; lia) ltac:(cbn [b_w bset_w]; lia)
                    ltac:(apply (dist_factsA_w b w5); [exact DF | rewrite Ewin5, Ewin2; reflexivity
                                               | rewrite Ep5, Ep3, Ep2; reflexivity
                                               | rewrite El5, El3, El2; reflexivity | rewrite Ews5, Ews2; reflexivity
                                               | rewrite Ewh5, Ewh2; reflexivity | exact Hin5 | exact Hh5 | exact Hb5]))
        as DFA.
      cbn [b_w bset_w] in DFA.
      destruct (dist_check w5) as [[|] w6 | w6 | rc w6] eqn:Ec; [| | contradiction | contradiction].
      + (* MATCH's head *)
        destruct DFA as (Ew6 & R6 & MS6 & DK). subst w6.
        rewrite (lift_run (back_dist_am op) b true w5 ltac:(rewrite Erest5; first [exact Ec | reflexivity])).
        exists R6, M5, dist_M.
        split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS2 (mstepsF_trans s6a_segs RNG _ _ _ MS3
                         (mstepsF_trans s6a_segs RNG _ _ _ MS5 MS6)))|].
        split; [reflexivity|].
        split; [eapply ib_mframe_trans; [exact MF2 | eapply ib_mframe_trans; [exact MF3 | exact MF5]]|].
        exists I0. exact DK.
      + (* too far back *)
        destruct DFA as (R6 & M6 & MS6 & P6).
        apply (BD w6 R6 M6); [rewrite Erest5; first [exact Ec | reflexivity]
                 | exact (mstepsF_trans s6a_segs RNG _ _ _ MS2 (mstepsF_trans s6a_segs RNG _ _ _ MS3
                            (mstepsF_trans s6a_segs RNG _ _ _ MS5 MS6))) |].
        destruct P6 as (P1 & Pr).
        split; [eapply ib_mframe_trans; [exact MF2 | eapply ib_mframe_trans; [exact MF3 |
                  eapply ib_mframe_trans; [exact MF5 | exact P1]]] | exact Pr].
    - (* an invalid distance code *)
      destruct (ds_badA v C RNG FP (bset_w (bset_w b w2) w3) I0 R3 M3 (code_op h) HM3 HF3 HV3 G25_3 G22_3 G11
                  ltac:(rewrite L64; discriminate) ltac:(lia) C296_3
                  ltac:(cbn [b_w bset_w]; rewrite El3, El2; lia) ltac:(cbn [b_w bset_w]; rewrite Ep3, Ep2; lia))
        as (R4 & M4 & MS4 & P4).
      apply (BD (dt_badw MSG_invalid_distance_code w3) R4 M4);
        [rewrite Erest, E3; apply tail_bad; lia
        | exact (mstepsF_trans s6a_segs RNG _ _ _ MS2 (mstepsF_trans s6a_segs RNG _ _ _ MS3 MS4)) |].
      destruct P4 as (P1 & Pr).
      split; [eapply ib_mframe_trans; [exact MF2 | eapply ib_mframe_trans; [exact MF3 | exact P1]] | exact Pr].
  Qed.
End All.
End FXG.
