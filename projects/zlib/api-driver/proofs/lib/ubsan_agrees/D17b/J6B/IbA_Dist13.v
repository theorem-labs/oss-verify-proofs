(* E24b, IbA_Dist13 (          ): LEN's length / distance part, whole: from the symbol's end (ls_E) with a length
   symbol, lift (back_dist_am op) against the machine: the copy's start (dc_S) when the distance is good, the dispatch
   with mode = BAD for an invalid distance code or one too far back, inf_leave for a dry input. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6B Require Import IbCtx6 IbLib6 IbPull6 IbMem6 IbA_LenSym0 IbA_LenSym2
  IbA_LenTab IbA_LenSym5 IbA_Dist0 IbA_Dist3 IbA_Dist4 IbA_Dist9 IbA_Dist10 IbA_Dist11 IbA_Dist12.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec.FPState}.
Section All.
  Variable v : ibcv.
  Hypothesis C : ibctx v.

  (* at the copy's start *)
  Definition dc_pre (b0 b2 : ibst) (I0 : Z) (M : word -> option byte) (R1 : bvmap 5 word)
             (M1 : word -> option byte) : Prop :=
    ib_mframe v M M1 /\ IBMEM v b2 I0 M1 /\ IBFIX v R1 /\ IBVARS v (b_w b2) R1
    /\ cell s6u_segs M1 (bc_S v + 108) 4 (is_length (w_s (b_w b2)))
    /\ cell s6u_segs M1 (bc_S v + 112) 4 (is_offset (w_s (b_w b2)))
    /\ b_i b2 = b_i b0 /\ b_o b2 = b_o b0
    /\ ir_put (w_r (b_w b2)) = ir_put (w_r (b_w b0)) /\ ir_left (w_r (b_w b2)) = ir_left (w_r (b_w b0))
    /\ is_mode (w_s (b_w b2)) = is_mode (w_s (b_w b0)) /\ is_wsize (w_s (b_w b2)) = is_wsize (w_s (b_w b0))
    /\ is_whave (w_s (b_w b2)) = is_whave (w_s (b_w b0)) /\ is_window (w_s (b_w b2)) = is_window (w_s (b_w b0))
    /\ 3 <= is_length (w_s (b_w b2)) <= 258 /\ 1 <= is_offset (w_s (b_w b2))
    /\ is_offset (w_s (b_w b2)) <= is_wsize (w_s (b_w b2))
                                  - (if is_whave (w_s (b_w b2)) <? is_wsize (w_s (b_w b2))
                                     then ir_left (w_r (b_w b2)) else 0)
    /\ 0 <= ir_hold (w_r (b_w b2)) < 2 ^ ir_bits (w_r (b_w b2)) /\ 0 <= ir_bits (w_r (b_w b2)) < 64
    /\ (forall j, 0 <= j < ir_have (w_r (b_w b2)) ->
                  0 <= arr_get (ic_input (w_c (b_w b2))) (ir_next (w_r (b_w b2)) + j) < 256).

  Lemma ds_all : forall (b : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte) (ext op : Z),
    IBMEM v b I0 M -> IBFIX v R -> IBVARS v (b_w b) R -> getr R 13 = zw op -> is_mode (w_s (b_w b)) = LEN ->
    16 <= op <= 21 -> Z.land op 32 = 0 -> Z.land op 64 = 0 ->
    3 <= is_length (w_s (b_w b)) -> is_length (w_s (b_w b)) + 2 ^ (op - 16) - 1 <= 258 ->
    tab_ok DISTS (cat (is_codes (w_s (b_w b))) (is_distcode (w_s (b_w b)))) (is_distbits (w_s (b_w b))) ext = true ->
    ext <= cext (is_distcode (w_s (b_w b))) -> ib_cofs (is_distcode (w_s (b_w b))) ->
    0 <= ir_hold (w_r (b_w b)) < 2 ^ ir_bits (w_r (b_w b)) -> 0 <= ir_bits (w_r (b_w b)) < 64 ->
    (forall j, 0 <= j < ir_have (w_r (b_w b)) ->
               0 <= arr_get (ic_input (w_c (b_w b))) (ir_next (w_r (b_w b)) + j) < 256) ->
    snd (ZArmsGen.ib_in (b_i b)) = [] -> zlength (snd (b_i b)) < 2 ^ 31 ->
    cell s6u_segs M (bc_S v + 108) 4 (is_length (w_s (b_w b))) ->
    0 <= is_wsize (w_s (b_w b)) < 2 ^ 31 -> 0 <= is_whave (w_s (b_w b)) < 2 ^ 31 ->
    0 <= ir_left (w_r (b_w b)) <= is_wsize (w_s (b_w b)) ->
    match lift ZArmsGen.ib_in (back_dist_am op) b with
    | BOk _ true b2 => exists R1 M1,
        msteps s6u_segs (mkst R (zw ls_E) M s6u_rom) (mkst R1 (zw dc_S) M1 s6u_rom) /\ dc_pre b b2 I0 M R1 M1
    | BOk _ false b2 => exists R1 M1,
        msteps s6u_segs (mkst R (zw ls_E) M s6u_rom) (mkst R1 (zw pcb_disp) M1 s6u_rom)
        /\ ib_mframe v M M1 /\ (exists I0', IBMEM v b2 I0' M1) /\ IBFIX v R1 /\ IBVARS v (b_w b2) R1
        /\ getr R1 11 = zw (is_mode (w_s (b_w b2)))
    | BOut _ b2 => exists R1 M1,
        msteps s6u_segs (mkst R (zw ls_E) M s6u_rom) (mkst R1 (zw pcb_leave) M1 s6u_rom)
        /\ ib_mframe v M M1 /\ IBMEM v b2 0 M1 /\ IBFIX v R1 /\ IBVARSL v (b_w b2) R1
        /\ getr R1 26 = zw (ir_ret (w_r (b_w b2)))
        /\ getr R1 18 = zw (if ir_ret (w_r (b_w b2)) =? Z_STREAM_END then 1 else 0)
    end.
  Proof.
    intros b I0 R M ext op HM HF HV G13 Hm Hop H32 H64 Hl3 Hl258 T Hext Hcofs Hh Hb Hin Hn Hz Clen Hws Hwh Hl.
    (* a leave anywhere: lift answers null_in with Z_BUF_ERROR *)
    assert (LV : forall w1 R1 M1, back_dist_am op (b_w b) = ALeave w1 ->
                 msteps s6u_segs (mkst R (zw ls_E) M s6u_rom) (mkst R1 (zw pcb_leave) M1 s6u_rom) ->
                 ds_leave_post v b w1 M R1 M1 ->
                 match lift ZArmsGen.ib_in (back_dist_am op) b with
                 | BOk _ true b2 => exists R1 M1,
                     msteps s6u_segs (mkst R (zw ls_E) M s6u_rom) (mkst R1 (zw dc_S) M1 s6u_rom) /\ dc_pre b b2 I0 M R1 M1
                 | BOk _ false b2 => exists R1 M1,
                     msteps s6u_segs (mkst R (zw ls_E) M s6u_rom) (mkst R1 (zw pcb_disp) M1 s6u_rom)
                     /\ ib_mframe v M M1 /\ (exists I0', IBMEM v b2 I0' M1) /\ IBFIX v R1 /\ IBVARS v (b_w b2) R1
                     /\ getr R1 11 = zw (is_mode (w_s (b_w b2)))
                 | BOut _ b2 => exists R1 M1,
                     msteps s6u_segs (mkst R (zw ls_E) M s6u_rom) (mkst R1 (zw pcb_leave) M1 s6u_rom)
                     /\ ib_mframe v M M1 /\ IBMEM v b2 0 M1 /\ IBFIX v R1 /\ IBVARSL v (b_w b2) R1
                     /\ getr R1 26 = zw (ir_ret (w_r (b_w b2)))
                     /\ getr R1 18 = zw (if ir_ret (w_r (b_w b2)) =? Z_STREAM_END then 1 else 0)
                 end).
    { intros w1 R1 M1 E MS P. rewrite (lift_ex_leave (back_dist_am op) b w1 Hn E).
      destruct P as (P1 & P2 & P3 & P4 & P5 & P6). exists R1, M1. cbn [b_w].
      split; [exact MS|]. split; [exact P1|]. split; [exact P2|]. split; [exact P3|]. split; [exact P4|].
      split; [exact P5 | exact P6]. }
    (* a BAD exit: lift answers false *)
    assert (BD : forall w4 R1 M1, back_dist_am op (b_w b) = ARun false w4 ->
                 msteps s6u_segs (mkst R (zw ls_E) M s6u_rom) (mkst R1 (zw pcb_disp) M1 s6u_rom) ->
                 ds_bad_post v b w4 M R1 M1 ->
                 match lift ZArmsGen.ib_in (back_dist_am op) b with
                 | BOk _ true b2 => exists R1 M1,
                     msteps s6u_segs (mkst R (zw ls_E) M s6u_rom) (mkst R1 (zw dc_S) M1 s6u_rom) /\ dc_pre b b2 I0 M R1 M1
                 | BOk _ false b2 => exists R1 M1,
                     msteps s6u_segs (mkst R (zw ls_E) M s6u_rom) (mkst R1 (zw pcb_disp) M1 s6u_rom)
                     /\ ib_mframe v M M1 /\ (exists I0', IBMEM v b2 I0' M1) /\ IBFIX v R1 /\ IBVARS v (b_w b2) R1
                     /\ getr R1 11 = zw (is_mode (w_s (b_w b2)))
                 | BOut _ b2 => exists R1 M1,
                     msteps s6u_segs (mkst R (zw ls_E) M s6u_rom) (mkst R1 (zw pcb_leave) M1 s6u_rom)
                     /\ ib_mframe v M M1 /\ IBMEM v b2 0 M1 /\ IBFIX v R1 /\ IBVARSL v (b_w b2) R1
                     /\ getr R1 26 = zw (ir_ret (w_r (b_w b2)))
                     /\ getr R1 18 = zw (if ir_ret (w_r (b_w b2)) =? Z_STREAM_END then 1 else 0)
                 end).
    { intros w4 R1 M1 E MS P. rewrite (lift_run (back_dist_am op) b false w4 E).
      destruct P as (P1 & P2 & P3 & P4 & P5). exists R1, M1. cbn [b_w bset_w].
      split; [exact MS|]. split; [exact P1|]. split; [exact P2|]. split; [exact P3|]. split; [exact P4 | exact P5]. }
    (* the length's extra bits *)
    destruct (ds_lx v C b I0 R M op HM HF HV G13 Hop H32 H64 Hl3 Hl258 Hh Hb Hin Hn Hz Clen)
      as [(w2 & R2 & M2 & E2 & MS2 & P2) | (w2 & R2 & M2 & E2 & MS2 & P2)].
    2:{ apply (LV w2 R2 M2); [rewrite dist_A; exact (abind_leave' _ _ _ _ E2) | exact MS2 | exact P2]. }
    destruct P2 as (MF2 & HM2 & HF2 & HV2 & Cl2 & Ec2 & Ep2 & El2 & Em2 & Ews2 & Ewh2 & Ewin2 & Edc2 & Edb2 & Eco2
                    & Hlen2 & Hh2 & Hb2 & Hin2).
    assert (Erest : back_dist_am op (b_w b) = dist_rest w2) by (rewrite dist_A; exact (abind_run' _ _ _ _ _ E2)).
    (* the distance symbol *)
    destruct (ds_dec v C (bset_w b w2) I0 R2 M2 ext HM2 HF2 HV2 ltac:(cbn [b_w bset_w]; rewrite Em2; exact Hm)
                ltac:(cbn [b_w bset_w]; rewrite Eco2, Edc2, Edb2; exact T)
                ltac:(cbn [b_w bset_w]; rewrite Edc2; exact Hext) ltac:(cbn [b_w bset_w]; rewrite Edc2; exact Hcofs)
                Hh2 Hb2 Hin2 Hn Hz Cl2)
      as [(w3 & R3 & M3 & E3 & MS3 & P3) | (h & w3 & R3 & M3 & E3 & MS3 & P3)].
    { apply (LV w3 R3 M3); [rewrite Erest; exact E3 | exact (msteps_trans s6u_segs _ _ _ MS2 MS3) |].
      destruct P3 as (P1 & Pr). split; [eapply ib_mframe_trans; [exact MF2 | exact P1] | exact Pr]. }
    destruct P3 as (MF3 & HM3 & HF3 & HV3 & G14 & G11 & G12 & Es3 & Ec3 & Ep3 & El3 & Hh3 & Hb3 & Hin3 & NL3 & TM3
                    & Hc3 & Cl3).
    cbn [b_w bset_w] in Es3, Ec3, Ep3, El3, Cl3, E3.
    change (IBMEM v (bset_w b w3) I0 M3) in HM3.
    destruct (land64_cases (code_op h)) as [L0|L64].
    - (* offset = val, the offset's extra bits *)
      apply term_ok_DISTS in TM3. destruct TM3 as (Bh & [(O16 & V1 & VX & O29) | (O64 & _)]); [|exfalso; lia].
      rewrite L0 in G11.
      destruct (ds_off v C (bset_w b w3) I0 h R3 M3 HM3 HF3 HV3 G14 G11 G12 Hc3 ltac:(lia) V1 VX Hh3 Hb3 Hin3 Hn Hz
                  Cl3)
        as [(w5 & R5 & M5 & E5 & MS5 & P5) | (w5 & R5 & M5 & E5 & MS5 & P5)].
      2:{ apply (LV w5 R5 M5); [rewrite Erest, E3, tail_x by exact L0; exact (abind_leave' _ _ _ _ E5)
                               | exact (msteps_trans s6u_segs _ _ _ MS2 (msteps_trans s6u_segs _ _ _ MS3 MS5)) |].
          destruct P5 as (P1 & Pr). split; [eapply ib_mframe_trans; [exact MF2 | eapply ib_mframe_trans; [exact MF3 | exact P1]]
                                           | exact Pr]. }
      destruct P5 as (MF5 & HM5 & HF5 & HV5 & G12' & Cl5 & Co5 & Ec5 & Ep5 & El5 & Em5 & Ews5 & Ewh5 & Ewin5 & Elen5
                      & Hoff5 & Hh5 & Hb5 & Hin5).
      cbn [b_w bset_w] in Ec5, Ep5, El5, Em5, Ews5, Ewh5, Ewin5, Elen5.
      assert (Erest5 : back_dist_am op (b_w b) = dist_check w5)
        by (rewrite Erest, E3, tail_x by exact L0; exact (abind_run' _ _ _ _ _ E5)).
      rewrite Es3 in Em5, Ews5, Ewh5, Ewin5, Elen5.
      destruct (ds_check v C (bset_w b w5) I0 R5 M5 HM5 HF5 HV5 G12'
                  ltac:(cbn [b_w bset_w]; rewrite Ews5, Ews2; exact Hws)
                  ltac:(cbn [b_w bset_w]; rewrite Ewh5, Ewh2; exact Hwh)
                  ltac:(cbn [b_w bset_w]; rewrite El5, El3, El2, Ews5, Ews2; exact Hl)
                  ltac:(cbn [b_w bset_w]; lia))
        as [(Ec & R6 & MS6 & HF6 & HV6 & G12'' & FR6 & Ok) | (Ec & R6 & M6 & MS6 & P6)].
      + (* the copy *)
        rewrite (lift_run (back_dist_am op) b true w5 ltac:(rewrite Erest5; exact Ec)).
        exists R6, M5.
        split; [exact (msteps_trans s6u_segs _ _ _ MS2 (msteps_trans s6u_segs _ _ _ MS3
                         (msteps_trans s6u_segs _ _ _ MS5 MS6)))|].
        unfold dc_pre. cbn [b_w bset_w b_i b_o] in *.
        split; [eapply ib_mframe_trans; [exact MF2 | eapply ib_mframe_trans; [exact MF3 | exact MF5]]|].
        split; [exact HM5|]. split; [exact HF6|]. split; [exact HV6|].
        split; [exact Cl5|]. split; [exact Co5|]. split; [reflexivity|]. split; [reflexivity|].
        split; [rewrite Ep5, Ep3, Ep2; reflexivity|]. split; [rewrite El5, El3, El2; reflexivity|].
        split; [rewrite Em5, Em2; reflexivity|]. split; [rewrite Ews5, Ews2; reflexivity|].
        split; [rewrite Ewh5, Ewh2; reflexivity|]. split; [rewrite Ewin5, Ewin2; reflexivity|].
        split; [rewrite Elen5; lia|]. split; [lia|]. split; [exact Ok|].
        split; [exact Hh5|]. split; [exact Hb5 | exact Hin5].
      + (* too far back *)
        apply (BD (dt_badw MSG_invalid_distance_too_far_back w5) R6 M6); [rewrite Erest5; exact Ec
                 | exact (msteps_trans s6u_segs _ _ _ MS2 (msteps_trans s6u_segs _ _ _ MS3
                            (msteps_trans s6u_segs _ _ _ MS5 MS6))) |].
        destruct P6 as (P1 & P2' & P3' & P4' & P5').
        split; [eapply ib_mframe_trans; [exact MF2 | eapply ib_mframe_trans; [exact MF3 |
                  eapply ib_mframe_trans; [exact MF5 | exact P1]]]|].
        split; [exact P2'|]. split; [exact P3'|]. split; [exact P4' | exact P5'].
    - (* an invalid distance code *)
      rewrite L64 in G11.
      destruct (ds_bad v C (bset_w b w3) I0 R3 M3 HM3 HF3 HV3 G11) as (R4 & M4 & MS4 & P4).
      apply (BD (dt_badw MSG_invalid_distance_code w3) R4 M4);
        [rewrite Erest, E3; apply tail_bad; lia
        | exact (msteps_trans s6u_segs _ _ _ MS2 (msteps_trans s6u_segs _ _ _ MS3 MS4)) |].
      destruct P4 as (P1 & P2' & P3' & P4' & P5').
      split; [eapply ib_mframe_trans; [exact MF2 | eapply ib_mframe_trans; [exact MF3 | exact P1]]|].
      split; [exact P2'|]. split; [exact P3'|]. split; [exact P4' | exact P5'].
  Qed.
End All.
End FXG.
