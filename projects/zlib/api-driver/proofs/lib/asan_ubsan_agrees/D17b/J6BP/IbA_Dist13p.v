(* unit-d (ZIB_P DIST,           ): the P twin of           's                on the plain dsl build: LEN's length /
   distance part, whole:        's IbA_DistSp.dist_arm_stmt, from dist_E (+0xae8) with a length symbol, lift
   (back_dist_am op) against the machine: MATCH's head (dist_M, dc_pre) when the distance is good, the dispatch with
   mode = BAD for an invalid distance code or one too far back, inf_leave for a dry input. The distance symbol's
   decode (dd_S to dd_T, +0xd54) is        's IbA_Dist9p.ds_dec. NEW. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP Require Import IbCtx6p IbLib6p IbPull6p IbMem6p IbA_LenSym0p IbA_LenTabp
  IbA_LenSym5p IbA_DistSp IbA_Dist0p IbA_Dist1p IbA_Dist3p IbA_Dist4p IbA_Dist9p IbA_Dist10p IbA_Dist11p
  IbA_Dist12p.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Lemma land64_cases : forall x, Z.land x 64 = 0 \/ Z.land x 64 = 64.
Proof.
  intros x. destruct (Z.testbit x 6) eqn:T; [right | left]; apply Z.bits_inj'; intros n Hn; rewrite Z.land_spec.
  - destruct (Z.eq_dec n 6) as [->|N]; [rewrite T; reflexivity|].
    change 64 with (2 ^ 6). rewrite Z.pow2_bits_false by lia. apply andb_false_r.
  - rewrite Z.bits_0. destruct (Z.eq_dec n 6) as [->|N]; [rewrite T; reflexivity|].
    change 64 with (2 ^ 6). rewrite Z.pow2_bits_false by lia. apply andb_false_r.
Qed.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.
Section All.
  Variable v : ibcv.
  Hypothesis C : ibctx v.

  (* the distance half keeps the facts of dist_facts that are not about the input's bits *)
  Lemma dist_facts_w : forall (b : ibst) (w' : iw), dist_facts v b ->
    is_window (w_s w') = is_window (w_s (b_w b)) -> ir_put (w_r w') = ir_put (w_r (b_w b)) ->
    ir_left (w_r w') = ir_left (w_r (b_w b)) -> is_wsize (w_s w') = is_wsize (w_s (b_w b)) ->
    is_whave (w_s w') = is_whave (w_s (b_w b)) ->
    (forall j, 0 <= j < ir_have (w_r w') -> 0 <= arr_get (ic_input (w_c w')) (ir_next (w_r w') + j) < 256) ->
    0 <= ir_hold (w_r w') < 2 ^ ir_bits (w_r w') -> 0 <= ir_bits (w_r w') < 64 ->
    dist_facts v (bset_w b w').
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

  Lemma dist_arm : dist_arm_stmt v.
  Proof.
    unfold dist_arm_stmt. intros b I0 R M here dext DE.
    (* zlib 1.4 (                 ): dist_entry, lx_post and ds_tail_pre have no `in()'s descriptor in s9` part,
       lx_post no `a2 = -1` part (IbA_DistSp, IbA_Dist12p, IbA_Dist9p) *)
    destruct DE as (HM & HF & HV & Hm & G8 & G11 & TL & NL & Hop0 & H32 & H64 & Elen & Clen0 & T & Hext
                    & Hcofs & DF).
    pose proof DF as DF'.
    destruct DF' as [Din Dh Db Dwl Dwb Dput Dleft Dpl Dws Dwh Dnil Dlen Dout Dcalls].
    destruct (term_ok_LENS 15 here TL) as (_ & [(O0 & _) | [(O16 & V3 & VX & O21) | (O64 & _)]]);
      [exfalso; exact (Hop0 O0) | | exfalso; exact (O64 H64)].
    remember (code_op here) as op eqn:Eop.
    rewrite Z.shiftl_1_l in VX.
    assert (Clen : cell DPImg.psegs M (bc_S v + 108) 4 (is_length (w_s (b_w b)))) by (rewrite Elen; exact Clen0).
    assert (G8' : getr R 8 = zw (is_length (w_s (b_w b)))) by (rewrite Elen; exact G8).
    rewrite <- Elen in V3, VX.
    pose proof (Dws) as (Hws1 & Hws2).
    assert (Hws : 0 <= is_wsize (w_s (b_w b)) < 2 ^ 31) by lia.
    assert (Hwh : 0 <= is_whave (w_s (b_w b)) < 2 ^ 31) by lia.
    assert (Hl : 0 <= ir_left (w_r (b_w b)) <= is_wsize (w_s (b_w b))) by lia.
    (* a leave anywhere: lift answers null_in with Z_BUF_ERROR *)
    assert (LV : forall w1 R1 M1, back_dist_am op (b_w b) = ALeave w1 ->
                 msteps DPImg.psegs (mkst R (zw dist_E) M s6p_rom) (mkst R1 (zw pcb_leave) M1 s6p_rom) ->
                 lx_leave_post v b w1 M R1 M1 ->
                 exists R' M' pc', msteps DPImg.psegs (mkst R (zw dist_E) M s6p_rom) (mkst R' (zw pc') M' s6p_rom)
                   /\ match lift ZArmsGen.ib_in (back_dist_am op) b with
                      | BOk _ true b' => pc' = dist_M /\ ib_mframe v M M' /\ exists I0', dc_pre v b' I0' R' M'
                      | BOk _ false b' => ib_arm_post v (BOk unit tt b') M R' M' pc'
                      | BOut _ b' => ib_arm_post v (BOut unit b') M R' M' pc'
                      end).
    { intros w1 R1 M1 E MS P. exists R1, M1, pcb_leave. split; [exact MS|].
      rewrite (lift_ex_leave (back_dist_am op) b w1 Dnil E).
      destruct P as (P1 & P2 & P3 & P4 & P5 & P6). unfold ib_arm_post. cbn [b_w].
      split; [exact P1|]. split; [reflexivity|]. split; [exists 0; exact P2|]. split; [exact P3|].
      split; [exact P4|]. split; [exact P5 | exact P6]. }
    (* a BAD exit: lift answers false *)
    assert (BD : forall w4 R1 M1, back_dist_am op (b_w b) = ARun false w4 ->
                 msteps DPImg.psegs (mkst R (zw dist_E) M s6p_rom) (mkst R1 (zw pcb_disp) M1 s6p_rom) ->
                 ds_bad_post v b w4 M R1 M1 ->
                 exists R' M' pc', msteps DPImg.psegs (mkst R (zw dist_E) M s6p_rom) (mkst R' (zw pc') M' s6p_rom)
                   /\ match lift ZArmsGen.ib_in (back_dist_am op) b with
                      | BOk _ true b' => pc' = dist_M /\ ib_mframe v M M' /\ exists I0', dc_pre v b' I0' R' M'
                      | BOk _ false b' => ib_arm_post v (BOk unit tt b') M R' M' pc'
                      | BOut _ b' => ib_arm_post v (BOut unit b') M R' M' pc'
                      end).
    { intros w4 R1 M1 E MS P. exists R1, M1, pcb_disp. split; [exact MS|].
      rewrite (lift_run (back_dist_am op) b false w4 E).
      destruct P as (P1 & P2 & P3 & P4 & P5). unfold ib_arm_post. cbn [b_w bset_w].
      split; [exact P1|]. split; [reflexivity|]. split; [exact P2|]. split; [exact P3|]. split; [exact P4 | exact P5]. }
    (* the length's extra bits *)
    destruct (ds_lx v C b I0 R M op HM HF HV G11 G8' ltac:(lia) H64
                ltac:(lia) ltac:(lia) Dh Db Din Dnil Dlen Clen)
      as [(w2 & R2 & M2 & E2 & MS2 & P2) | (w2 & R2 & M2 & E2 & MS2 & P2)].
    2:{ apply (LV w2 R2 M2); [rewrite dist_A; exact (abind_leave' _ _ _ _ E2) | exact MS2 | exact P2]. }
    destruct P2 as (MF2 & HM2 & HF2 & HV2 & Cl2 & Ec2 & Ep2 & El2 & Em2 & Ews2 & Ewh2 & Ewin2 & Edc2
                    & Edb2 & Eco2 & Hlen2 & Hh2 & Hb2 & Hin2).
    assert (Erest : back_dist_am op (b_w b) = dist_rest w2) by (rewrite dist_A; exact (abind_run' _ _ _ _ _ E2)).
    (* the distance symbol *)
    destruct (ds_dec v C (bset_w b w2) I0 R2 M2 dext HM2 HF2 HV2 ltac:(cbn [b_w bset_w]; rewrite Em2; exact Hm)
                ltac:(cbn [b_w bset_w]; rewrite Eco2, Edc2, Edb2; exact T)
                ltac:(cbn [b_w bset_w]; rewrite Edc2; exact Hext)
                ltac:(cbn [b_w bset_w]; rewrite Edc2; exact Hcofs)
                Hh2 Hb2 Hin2 Dnil Dlen Cl2)
      as [(w3 & R3 & M3 & E3 & MS3 & P3) | (h & w3 & R3 & M3 & E3 & MS3 & P3)].
    { apply (LV w3 R3 M3); [rewrite Erest; exact E3 | exact (msteps_trans DPImg.psegs _ _ _ MS2 MS3) |].
      destruct P3 as (P1 & Pr). split; [eapply ib_mframe_trans; [exact MF2 | exact P1] | exact Pr]. }
    destruct P3 as (MF3 & HM3 & HFL3 & HV3 & G13 & G10 & G8h & Es3 & Ec3 & Ep3 & El3 & Hh3 & Hb3 & Hin3 & NL3
                    & TM3 & Hc3 & Cl3).
    cbn [b_w bset_w] in Es3, Ec3, Ep3, El3, E3.
    destruct (land64_cases (code_op h)) as [L0|L64].
    - (* offset = val, the offset's extra bits *)
      destruct (term_ok_DISTS 15 h TM3) as (Bh & [(O16h & V1 & VXh & O29) | (O64h & _)]);
        [| exfalso; exact (O64h L0)].
      rewrite L0 in G10.
      destruct (ds_off v C (bset_w b w3) I0 h R3 M3 HM3 HFL3 HV3 G13 G10 G8h ltac:(lia) V1 VXh Hh3 Hb3 Hin3
                  Dnil Dlen Cl3)
        as [(w5 & R5 & M5 & E5 & MS5 & P5) | (w5 & R5 & M5 & E5 & MS5 & P5)].
      2:{ apply (LV w5 R5 M5); [rewrite Erest, E3, tail_x by exact L0; exact (abind_leave' _ _ _ _ E5)
                               | exact (msteps_trans DPImg.psegs _ _ _ MS2 (msteps_trans DPImg.psegs _ _ _ MS3 MS5)) |].
          destruct P5 as (P1 & Pr).
          split; [eapply ib_mframe_trans; [exact MF2 | eapply ib_mframe_trans; [exact MF3 | exact P1]] | exact Pr]. }
      destruct P5 as (MF5 & HM5 & HF5 & HV5 & G8o & Cl5 & Co5 & Ec5 & Ep5 & El5 & Em5 & Ews5 & Ewh5 & Ewin5 & Elen5
                      & Hoff5 & Hh5 & Hb5 & Hin5).
      cbn [b_w bset_w] in Ec5, Ep5, El5, Em5, Ews5, Ewh5, Ewin5, Elen5.
      assert (Erest5 : back_dist_am op (b_w b) = dist_check w5)
        by (rewrite Erest, E3, tail_x by exact L0; exact (abind_run' _ _ _ _ _ E5)).
      rewrite Es3 in Em5, Ews5, Ewh5, Ewin5, Elen5.
      destruct (ds_check v C (bset_w b w5) I0 R5 M5 HM5 HF5 HV5 G8o
                  ltac:(cbn [b_w bset_w]; rewrite Ews5, Ews2; exact Hws)
                  ltac:(cbn [b_w bset_w]; rewrite Ewh5, Ewh2; exact Hwh)
                  ltac:(cbn [b_w bset_w]; rewrite El5, El3, El2, Ews5, Ews2; exact Hl)
                  ltac:(cbn [b_w bset_w]; lia))
        as [(Ec & R6 & MS6 & HF6 & HV6 & G8'' & FR6 & Ok) | (Ec & R6 & M6 & MS6 & P6)].
      + (* MATCH's head *)
        rewrite (lift_run (back_dist_am op) b true w5 ltac:(rewrite Erest5; exact Ec)).
        exists R6, M5, dist_M.
        split; [exact (msteps_trans DPImg.psegs _ _ _ MS2 (msteps_trans DPImg.psegs _ _ _ MS3
                         (msteps_trans DPImg.psegs _ _ _ MS5 MS6)))|].
        split; [reflexivity|].
        split; [eapply ib_mframe_trans; [exact MF2 | eapply ib_mframe_trans; [exact MF3 | exact MF5]]|].
        exists I0. cbn [b_w bset_w] in HV6, Ok.
        constructor; cbn [b_w bset_w].
        * exact HM5.
        * exact (IBFIX_L v R6 HF6).
        * exact HV6.
        * rewrite Em5, Em2. exact Hm.
        * exact Cl5.
        * exact Co5.
        * rewrite Elen5. lia.
        * lia.
        * exact Ok.
        * apply dist_facts_w; [exact DF | rewrite Ewin5, Ewin2; reflexivity | rewrite Ep5, Ep3, Ep2; reflexivity
                               | rewrite El5, El3, El2; reflexivity | rewrite Ews5, Ews2; reflexivity
                               | rewrite Ewh5, Ewh2; reflexivity | exact Hin5 | exact Hh5 | exact Hb5].
      + (* too far back *)
        apply (BD (dt_badw MSG_invalid_distance_too_far_back w5) R6 M6); [rewrite Erest5; exact Ec
                 | exact (msteps_trans DPImg.psegs _ _ _ MS2 (msteps_trans DPImg.psegs _ _ _ MS3
                            (msteps_trans DPImg.psegs _ _ _ MS5 MS6))) |].
        destruct P6 as (P1 & P2' & P3' & P4' & P5').
        split; [eapply ib_mframe_trans; [exact MF2 | eapply ib_mframe_trans; [exact MF3 |
                  eapply ib_mframe_trans; [exact MF5 | exact P1]]]|].
        split; [exact P2'|]. split; [exact P3'|]. split; [exact P4' | exact P5'].
    - (* an invalid distance code *)
      rewrite L64 in G10.
      destruct (ds_bad v C (bset_w b w3) I0 R3 M3 HM3 HFL3 HV3 G10) as (R4 & M4 & MS4 & P4).
      apply (BD (dt_badw MSG_invalid_distance_code w3) R4 M4);
        [rewrite Erest, E3; apply tail_bad; lia
        | exact (msteps_trans DPImg.psegs _ _ _ MS2 (msteps_trans DPImg.psegs _ _ _ MS3 MS4)) |].
      destruct P4 as (P1 & P2' & P3' & P4' & P5').
      split; [eapply ib_mframe_trans; [exact MF2 | eapply ib_mframe_trans; [exact MF3 | exact P1]]|].
      split; [exact P2'|]. split; [exact P3'|]. split; [exact P4' | exact P5'].
  Qed.
End All.
End FXG.
