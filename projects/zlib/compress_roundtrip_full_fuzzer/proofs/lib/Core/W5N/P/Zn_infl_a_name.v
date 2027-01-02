(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* W5N (                  , N6: gzip and auto-detect). NEW (                     from Zn_infl_a_comment.v). inflate's
   NAME arm on rt292, at PATGz: COMMENT's code at        ..        with the FNAME bit (0x800: byte 1, bit 3), one more
   store (length := 0, sw zero,92(s9)) before mode := COMMENT, and the fall into COMMENT (       ,
   Zn_infl_a_comment.cm_core). COMMENT's layout, for reference:
   -        : FCOMMENT off (flags & 0x1000 = 0: byte 1 of flags, bit 4) goes to mode := HCRC (       ) and on into HCRC;
   -        : no input: the leave (       );
   -        ..       : the zero scan (Z/InflateArms.scan_zero; state->head is NULL), s3 the byte read;
   -        ..       : with the header crc on, check = crc32(check, next, copy) over the input (crc32_callK);
   -        : a byte not zero: have -= copy, next += copy, the leave (       ); else the same, s3 back from the frame,
     mode := HCRC, into HCRC (       , Zn_infl_a_hcrc.hcrc_core).
   The model: Zn_gzh_model.arm_COMMENT_* (      's J6U, moved). *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Image
  ubsan_halts.Lib.ZBridge ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.P.Z_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5N.P.Z_ikit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5N.P.Z_infl_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5N.P.Z_infl_defs2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5N.P.Zg_infl_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.P.Z_infl_pure.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.P.Z_infl_pure2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.P.Zh_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5N.P.Zg_infl_pure.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.InflateArms.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.Inflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefInflateSafeD.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefInflateSafeTY.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefInflateArmLib.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefInflateSafeH.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5N.P.Zn_crc_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5N.P.Zn_gz_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5N.P.Zn_gzh_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5N.P.Zn_gzh_model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5N.P.Zn_infl_loop0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5N.P.Zn_infl_a_hcrc.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5N.P.Zn_infl_a_comment.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZL2W.RtImage.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.WalkStore.
Local Notation psegs := RtImage.rt_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).

Definition PC_NM_L : Z := (symaddr (Symbols.Plain.s_inflate + 0x11b4)%Z).
Definition PC_NM_X : Z := (symaddr (Symbols.Plain.s_inflate + 0x1200)%Z).

(** the zero scan: from copy k (s0 = next + k, s11 = k, a4 = k + 1) to the scan's end at         *)
Lemma nm_loop : forall n X s c r q x19 k l ms,
  SLOOP X (mkW s c r) PC_NM_L q x19 ms ->
  sc8 q = wz (il_NI (ix_L X) + ir_next r + k) -> sc27 q = wz k -> sc14 q = wz (k + 1) -> bv_unsigned (sc12 q) = ir_have r ->
  sc26 q = wz (il_NI (ix_L X) + ir_next r) ->
  0 <= k -> Z.of_nat n = ir_have r - k -> (0 < n)%nat ->
  ix_ok X -> REGS c r -> ic_input c = ix_input X -> arr_len (ix_input X) < 2^31 -> is_head s = 0 ->
  let res := loopZ (Z.of_nat n) (scan_step (ic_input c) (ir_next r) (ir_have r)) (k, l) in
  evt psegs (fun ms' => exists q', SLOOP X (mkW s c r) PC_NM_X q' (zxb (Z_to_bv 8 (snd res))) ms'
                        /\ sc8 q' = wz (il_NI (ix_L X) + ir_next r + fst res) /\ sc27 q' = wz (fst res)
                        /\ sc26 q' = wz (il_NI (ix_L X) + ir_next r)) ms.
Proof.
  induction n as [|n IH]; intros X s c r [x5 x6 x7 x8 x12 x13 x14 x15 x16 x17 x26 x27 x28 x30] x19 k l ms
    HL E8 E27 E14 E12 E26 Hk Hn Hpos XO HREGS Pin Pin1 Phd res; [lia|]. subst res.
  rewrite Nat2Z.inj_succ in *. rewrite loopZ_step by lia. (* the step: below, once the have bound is known *)
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  assert (HAV : ir_have r < 2^31) by (rewrite Pin in Rnh; lia).
  rewrite (scan_step_k (ic_input c) (ir_next r) (ir_have r) k l) by lia.
  destruct HL as (m & -> & HMEM). cbn [w_s w_c w_r sc5 sc6 sc7 sc8 sc12 sc13 sc14 sc15 sc16 sc17 sc26 sc27 sc28 sc30] in *. subst x8 x27 x14 x26.
  pose proof HMEM as ((jf & FRM) & STK & [ZS ST] & IN & OUT & MI & _). unfold iin in IN. unfold iframe_cells in FRM. cbn [w_r] in FRM.
  open_IST ST. open_isA GA. cbn [w_s] in GA.
  assert (NXT : 0 <= ir_next r + k < arr_len (ix_input X)) by (rewrite <- Pin; lia).
  pose proof (Rin (ir_next r + k)) as RBy. rewrite Pin in RBy.
  ix_open XO.
  unfold PC_NM_L.
  zs. rewrite Phd.
  pose proof (u8ro_read psegs _ _ _ (ir_next r + k) _ (wa (il_NI (ix_L X) + ir_next r + k)) IN (av8_nth _ _ _ NXT) ltac:(lia)
                ltac:(unfold wa; f_equal; lia)) as RD.
  zs. clear RD.
  rewrite <- Pin. set (v := arr_get (ic_input c) (ir_next r + k)) in *.
  assert (RV : 0 <= v < 256) by (subst v; exact (Rin (ir_next r + k))).
  cbv beta. rewrite (bv8_lit v RV).
  zs. zs. try br_true. zs. zs.
  zs. br_cases K.
  - (* the byte is 0: the scan ends at copy k + 1 *)
    assert (V0 : v = 0) by (rewrite ?unsigned_lit in K by lia; lia).
    replace (negb (v =? 0) && (k + 1 <? ir_have r)) with false by (rewrite V0; reflexivity). cbv iota. cbn [fst snd].
    rewrite (bv8_lit v RV).
    apply evt_done. eexists. split; [eapply SLOOP_intro; ired; [ireg .. | exact HMEM]|].
    cbn [sc8 sc27 sc26]. split; [ireg|]. split; [ireg| reflexivity].
  - assert (V1 : v <> 0) by (rewrite ?unsigned_lit in K by lia; lia).
    zs. zs. br_cases K2; rewrite ?unsigned_lit in K2 by lia; rewrite ?E12 in K2.
    + (* copy k + 1 below have: on *)
      replace (negb (v =? 0) && (k + 1 <? ir_have r)) with true
        by (symmetry; apply andb_true_intro; split; [apply negb_true_iff, Z.eqb_neq; exact V1| apply Z.ltb_lt; lia]).
      cbv iota. replace (Z.succ (Z.of_nat n) - 1) with (Z.of_nat n) by lia.
      eapply (IH X s c r (mkSC x5 x6 x7 _ x12 _ _ _ x16 x17 (wz (il_NI (ix_L X) + ir_next r)) _ x28 x30) _ (k + 1) v);
        [ eapply SLOOP_intro; ired; [ireg .. | exact HMEM] | cbn [sc8]; ireg | cbn [sc27]; ireg | cbn [sc14]; ireg | exact E12
        | reflexivity | lia | lia | lia | exact XO | exact HREGS | exact Pin | exact Pin1 | exact Phd ].
    + (* copy k + 1 = have: the end *)
      replace (negb (v =? 0) && (k + 1 <? ir_have r)) with false
        by (symmetry; apply andb_false_intro2, Z.ltb_ge; lia).
      cbv iota. cbn [fst snd]. rewrite (bv8_lit v RV).
      apply evt_done. eexists. split; [eapply SLOOP_intro; ired; [ireg .. | exact HMEM]|].
      cbn [sc8 sc27 sc26]. split; [ireg|]. split; [ireg| reflexivity].
Qed.

(** the scan's model result in Zn_gzh_model's terms *)
Definition nm_res (s : inflate_state) (c : icall) (r : iregs) (copy len : Z) : ares unit :=
  if negb (len =? 0) then ALeave (mkW (cm_s1 s c r copy) c (cm_r1 r copy))
  else arm_COMMENT (mkW (iset_mode (iset_length (cm_s1 s c r copy) 0) COMMENT) c (cm_r1 r copy)).

(** from the scan's end (       ): the header crc over the copy bytes, then the leave (       ) or HCRC (       ) *)
Lemma nm_tail : forall X s c r q copy len ms,
  SLOOP X (mkW s c r) PC_NM_X q (wz len) ms ->
  sc8 q = wz (il_NI (ix_L X) + ir_next r + copy) -> sc27 q = wz copy -> sc26 q = wz (il_NI (ix_L X) + ir_next r) ->
  1 <= copy <= ir_have r -> 0 <= len < 256 ->
  ix_ok X -> REGS c r -> PATGz X (mkW s c r) -> is_mode s = NAME ->
  evt psegs (fun ms' => IPOST X (nm_res s c r copy len) ms' /\ LINV X (wof (nm_res s c r copy len))) ms.
Proof.
  intros X s c r [x5 x6 x7 x8 x12 x13 x14 x15 x16 x17 x26 x27 x28 x30] copy len ms HL E8 E27 E26 HC HLN XO HREGS HP HM.
  pose proof HP as (P1 & Pwb & Phd & P4 & P5 & P6 & P7 & P8 & Pwin & Pin & Pin1 & Pout & Pout1 & [PL PHD] & POB). cbn [w_s w_c w_r] in *.
  assert (GZ : GZF (is_flags s)) by (destruct P5 as [E|[E|E]]; [rewrite HM in E; discriminate E| rewrite HM in E; discriminate E| exact E]).
  pose proof GZ as (GZ1 & GZ2 & GZ3).
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  assert (HISR : ISR s) by (split; assumption).
  assert (W4 : Z.land (is_wrap s) 4 = 4) by (destruct P1 as [E|E]; rewrite E; reflexivity).
  assert (HAV : ir_have r < 2^31) by (rewrite Pin in Rnh; lia).
  assert (REGS1 : REGS c (cm_r1 r copy)).
  { unfold cm_r1, REGS. ired. rewrite wrap32_id by lia.
    split; [lia|]. split; [lia|]. split; [lia|]. split; [exact Rp|]. split; [exact Rl|]. split; [exact Rpl|].
    split; [split; assumption|]. split; [exact Rin|]. split; [exact Rli| exact Rlo]. }
  assert (CKR : 0 <= is_check (cm_s1 s c r copy) < 2^32).
  { unfold cm_s1. destruct (hcrc_on s); [|exact P6]. cbn [is_check iset_check].
    apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.FillWinModel.crc32_upd_range. intros b Hb.
    eapply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.FillWinModel.arr_slice_In; [|exact Hb]. intros i _. exact (Rin i). }
  pose proof XO as XO0.
  destruct HL as (m & -> & HMEM). cbn [w_s w_c w_r sc5 sc6 sc7 sc8 sc12 sc13 sc14 sc15 sc16 sc17 sc26 sc27 sc28 sc30] in *. subst x8 x27 x26.
  pose proof HMEM as ((jf & FRM) & STK & [ZS ST] & IN & OUT & MI & MU & WM). unfold iframe_cells in FRM. cbn [w_r] in FRM.
  unfold iin in IN. unfold iout in OUT. unfold ix_W in MU.
  ix_open XO.
  pose proof (av8_zlength (ix_input X) (arr_len (ix_input X)) ltac:(lia)) as LIN.
  pose proof (iout_bytes_length (ix_rest0 X) c (ir_put r) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  open_IST ST. open_isA GA. open_izs ZS. cbn [w_s w_c w_r] in *. ifineS m.
  unfold PC_NM_X. rd_sub GA 28%nat 1%nat 1%nat. zs. clear RD.
  zs. rewrite ?(land_ones64 (is_flags s)) by lia. rewrite ?(unsigned_lit (is_flags s)) by lia. rewrite (byte1_eq (is_flags s) 1 2 512) by (reflexivity || lia).
  unfold nm_res, cm_s1, hcrc_on.
  destruct (Z.eqb_spec (Z.land (is_flags s) 512) 0) as [H0|H1]; cbn [negb andb].
  - (* no header crc: on to the byte test (       ) *)
    zs. try br_true.
    zs. br_cases KL; rewrite ?unsigned_lit in KL by lia.
    + (* a byte not zero: the leave (       ) *)
      replace (negb (len =? 0)) with true by (symmetry; apply negb_true_iff, Z.eqb_neq; exact KL). cbv iota.
      do 3 zs.
      itr_groups MUf WMf.
      apply evt_done. split.
      * cbn [IPOST]. unfold cm_r1. eapply ILEAVE_intro; ired; [ireg .. |].
        apply IMEML_intro; inorm.
        -- eexists _, jf. exact FRM.
        -- exact STK.
        -- eexists _, _, _, _, _; unfold izs_call_cells, izs_priv_cells, Z_ZCALLOC, Z_ZCFREE; cbn [app]; inorm; close_cells ZS.
        -- constructor; inorm; [unfold isA, isA_cells; inorm; close_cells GA| exact GT| exact Gl| exact Gw| exact Gc| exact Gwin| exact ARRS| exact LAY].
        -- exact IN.
        -- unfold iout. exact OUT.
        -- eassumption.
        -- exact MU.
        -- exact WM.
      * cbn [wof]. right; right. eapply PATGz_step; [exact HP| reflexivity| reflexivity| reflexivity| left; rewrite HM; unfold NAME, FLAGS, HCRC; lia
          | right; right; exact GZ| exact P6| reflexivity..| exact HISR].
    + (* the zero byte: s3 back, mode HCRC, into HCRC (       ) *)
      replace (negb (len =? 0)) with false by (symmetry; apply negb_false_iff, Z.eqb_eq; exact KL). cbv iota.
      do 6 zs.
      itr_groups MUf WMf.
      eapply (cm_core X (iset_mode (iset_length s 0) COMMENT) c (cm_r1 r copy) (mkSC x5 x6 x7 _ _ _ _ _ x16 x17 _ _ x28 x30)).
      * unfold cm_r1. eapply ILOOPg_intro; ired; [ireg .. |].
        apply IMEM_intro; inorm;
          [ exists jf; exact FRM | exact STK
          | eexists _, _, _, _, _; unfold izs_call_cells, izs_priv_cells, Z_ZCALLOC, Z_ZCFREE; cbn [app]; inorm; close_cells ZS
          | constructor; inorm; [unfold isA, isA_cells; inorm; close_cells GA| exact GT| exact Gl| exact Gw| exact Gc| exact Gwin| exact ARRS| exact LAY]
          | exact IN | unfold iout; exact OUT | eassumption | exact MU | exact WM ].
      * unfold cm_r1. cbn [sc26]. ired. ireg.
      * exact XO0.
      * exact REGS1.
      * eapply PATGz_step; [exact HP| reflexivity| reflexivity| reflexivity| left; unfold COMMENT, FLAGS, HCRC; cbn; lia
          | right; right; exact GZ| exact P6| reflexivity..| exact HISR].
      * reflexivity.
  - (* the header crc (wrap & 4 is on): crc32(check, next, copy) over the input (       ..       ) *)
    rewrite W4. cbn [Z.eqb negb andb].
    zs. try br_false.
    rd_sub GA 16%nat 0%nat 1%nat. zs. clear RD.
    zs. rewrite zx8_lit by lia. rewrite (Z.mod_small (is_wrap s) (2^8)) by lia. rewrite W4. zs. try br_false.
    pose proof (iin_slice_bytes m X (ir_next r) copy IN ltac:(lia) ltac:(lia) ltac:(rewrite <- Pin; lia)) as BY.
    assert (LSL : Z.of_nat (length (map (Z_to_bv 8) (arr_slice (ix_input X) (ir_next r) copy))) = copy).
    { rewrite length_map. unfold arr_slice. rewrite arr_slice_nat_length. lia. }
    assert (E224 : bv_unsigned (wz (bv_unsigned (ix_sp X) + -224)) = bv_unsigned (ix_sp X) + -224) by (apply unsigned_lit; lia).
    pose proof Rnh as Rnh'. rewrite Pin in Rnh'.
    do 4 zs. zs.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
      eapply evt_cut;
      [ eapply crc32_callK; [lia| lia| rewrite LSL; lia| rewrite LSL; lia| exact BY| eassumption| rewrite E224; exact STK| rewrite E224; lia
                            | rewrite E224; lia| left; rewrite LSL; lia| reflexivity| rewrite LSL; reflexivity]
      | cbv beta; unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.ZL2C.Crc32Iface.crc32_postS; rewrite ?E224; post_call psegs mm ] end.
    try clear STK. match goal with H : stk psegs _ (ix_lo X) _ |- _ => rename H into STK end.
    rewrite (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.ZL2C.Crc32Iface.map_unsigned_bytes (arr_slice (ix_input X) (ir_next r) copy)).
    2:{ apply Forall_forall. intros b Hb. eapply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.FillWinModel.arr_slice_In; [|exact Hb].
        intros i _. rewrite <- Pin. exact (Rin i). }
    rewrite <- Pin.
    do 7 zs.
    zs. br_cases KL; rewrite ?unsigned_lit in KL by lia.
    + replace (negb (len =? 0)) with true by (symmetry; apply negb_true_iff, Z.eqb_neq; exact KL). cbv iota.
      do 3 zs.
      itr_groups MUf WMf.
      apply evt_done. split.
      * cbn [IPOST]. unfold cm_r1, icrc32_upd. eapply ILEAVE_intro; ired; [ireg .. |].
        apply IMEML_intro; inorm.
        -- eexists _, jf. exact FRM.
        -- exact STK.
        -- eexists _, _, _, _, _; unfold izs_call_cells, izs_priv_cells, Z_ZCALLOC, Z_ZCFREE; cbn [app]; inorm; close_cells ZS.
        -- constructor; inorm; [unfold isA, isA_cells; inorm; close_cells GA| exact GT| exact Gl| exact Gw| exact Gc| exact Gwin| exact ARRS| exact LAY].
        -- exact IN.
        -- unfold iout. exact OUT.
        -- eassumption.
        -- exact MU.
        -- exact WM.
      * cbn [wof]. right; right. eapply PATGz_step; [exact HP| reflexivity| reflexivity| reflexivity| left; ired; rewrite HM; unfold NAME, FLAGS, HCRC; lia
          | right; right; exact GZ| | reflexivity..| exact HISR].
        unfold cm_s1, hcrc_on in CKR. rewrite W4 in CKR. replace (Z.land (is_flags s) 512 =? 0) with false in CKR by (symmetry; apply Z.eqb_neq; exact H1).
        exact CKR.
    + replace (negb (len =? 0)) with false by (symmetry; apply negb_false_iff, Z.eqb_eq; exact KL). cbv iota.
      do 6 zs.
      itr_groups MUf WMf.
      eapply (cm_core X _ c (cm_r1 r copy) (mkSC _ _ _ _ _ _ _ _ _ _ _ _ _ _)).
      * unfold cm_r1, icrc32_upd. eapply ILOOPg_intro; ired; [ireg .. |].
        apply IMEM_intro; inorm;
          [ exists jf; exact FRM | exact STK
          | eexists _, _, _, _, _; unfold izs_call_cells, izs_priv_cells, Z_ZCALLOC, Z_ZCFREE; cbn [app]; inorm; close_cells ZS
          | constructor; inorm; [unfold isA, isA_cells; inorm; close_cells GA| exact GT| exact Gl| exact Gw| exact Gc| exact Gwin| exact ARRS| exact LAY]
          | exact IN | unfold iout; exact OUT | eassumption | exact MU | exact WM ].
      * unfold cm_r1. cbn [sc26]. ired. ireg.
      * exact XO0.
      * exact REGS1.
      * eapply PATGz_step; [exact HP| reflexivity| reflexivity| reflexivity| left; unfold COMMENT, FLAGS, HCRC; cbn; lia
          | right; right; exact GZ| | reflexivity..| exact HISR].
        unfold cm_s1, hcrc_on in CKR. rewrite W4 in CKR. replace (Z.land (is_flags s) 512 =? 0) with false in CKR by (symmetry; apply Z.eqb_neq; exact H1).
        exact CKR.
      * reflexivity.
Qed.


(** the NAME arm from         at any registers (the dispatch's, or EXTRA's fall-through), at PATGz *)
Lemma nm_core : forall X s c r q ms,
  ILOOPg X (mkW s c r) PC_NAME q ms -> sc26 q = wz (il_NI (ix_L X) + ir_next r) ->
  ix_ok X -> REGS c r -> PATGz X (mkW s c r) -> is_mode s = NAME ->
  evt psegs (fun ms' => IPOST X (arm_NAME (mkW s c r)) ms' /\ LINV X (wof (arm_NAME (mkW s c r)))) ms.
Proof.
  intros X s c r [x5 x6 x7 x8 x12 x13 x14 x15 x16 x17 x26 x27 x28 x30] ms HL E26 XO HREGS HP HM.
  pose proof HP as (P1 & Pwb & Phd & P4 & P5 & P6 & P7 & P8 & Pwin & Pin & Pin1 & Pout & Pout1 & [PL PHD] & POB). cbn [w_s w_c w_r] in *.
  assert (GZ : GZF (is_flags s)) by (destruct P5 as [E|[E|E]]; [rewrite HM in E; discriminate E| rewrite HM in E; discriminate E| exact E]).
  pose proof GZ as (GZ1 & GZ2 & GZ3).
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  assert (HAV : ir_have r < 2^31) by (rewrite Pin in Rnh; lia).
  assert (HISR : ISR s) by (split; assumption).
  pose proof XO as XO0.
  destruct HL as (m & -> & HMEM). cbn [w_s w_c w_r sc5 sc6 sc7 sc8 sc12 sc13 sc14 sc15 sc16 sc17 sc26 sc27 sc28 sc30] in *. subst x26.
  pose proof HMEM as ((jf & FRM) & STK & [ZS ST] & IN & OUT & MI & MU & WM). unfold iframe_cells in FRM. cbn [w_r] in FRM.
  unfold iin in IN. unfold iout in OUT. unfold ix_W in MU.
  ix_open XO.
  pose proof (av8_zlength (ix_input X) (arr_len (ix_input X)) ltac:(lia)) as LIN.
  pose proof (iout_bytes_length (ix_rest0 X) c (ir_put r) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  open_IST ST. open_isA GA. open_izs ZS. cbn [w_s w_c w_r] in *. ifineS m.
  unfold PC_NAME. rd_sub GA 28%nat 1%nat 1%nat. zs. clear RD.
  zs. rewrite ?(land_ones64 (is_flags s)) by lia. rewrite ?(unsigned_lit (is_flags s)) by lia.
  rewrite (byte1_eq (is_flags s) 3 8 2048) by (reflexivity || lia).
  destruct (Z.eqb_spec (Z.land (is_flags s) 2048) 0) as [F0|F1]; cbv iota.
  - (* FCOMMENT off: mode := HCRC (       ), into HCRC *)
    rewrite (arm_NAME_skip_run s c r F0).
    zs. try br_false.
    zs. rewrite Phd. zs. try br_true.
    zs. zs. do 4 zs.
    itr_groups MUf WMf.
    eapply (cm_core X (iset_mode (iset_length s 0) COMMENT) c r (mkSC x5 x6 x7 _ _ x13 x14 x15 x16 x17 _ x27 x28 x30)).
    + eapply ILOOPg_intro; ired; [ireg .. |].
      apply IMEM_intro; inorm;
        [ exists jf; exact FRM | exact STK
        | eexists _, _, _, _, _; unfold izs_call_cells, izs_priv_cells, Z_ZCALLOC, Z_ZCFREE; cbn [app]; inorm; close_cells ZS
        | constructor; inorm; [unfold isA, isA_cells; inorm; close_cells GA| exact GT| exact Gl| exact Gw| exact Gc| exact Gwin| exact ARRS| exact LAY]
        | exact IN | unfold iout; exact OUT | eassumption | exact MU | exact WM ].
    + cbn [sc26]. ireg.
    + exact XO0.
    + exact HREGS.
    + eapply PATGz_step; [exact HP| reflexivity| reflexivity| reflexivity| left; unfold COMMENT, FLAGS, HCRC; cbn; lia
        | right; right; exact GZ| exact P6| reflexivity..| exact HISR].
    + reflexivity.
  - (* FCOMMENT *)
    zs. try br_true.
    zs. br_cases KH; rewrite ?unsigned_lit in KH by lia.
    + (* no input: the leave (       ) *)
      rewrite (arm_NAME_dry_run s c r F1 KH).
      zs.
      apply evt_done. split; [| cbn [wof]; right; right; exact HP].
      eapply ILEAVE_intro; ired; [ireg .. |]. eapply IMEML_of_IMEM; [exact HMEM| reflexivity..].
    + (* the scan from copy 0 *)
      do 5 zs.
      destruct (scan_zero (ic_input c) (ir_next r) (ir_have r)) as [copy len] eqn:ESZ.
      rewrite (arm_NAME_scan_run s c r copy len F1 KH ESZ). fold (nm_res s c r copy len).
      rewrite scan_zero_eq in ESZ.
      pose proof (scan_range (Z.to_nat (ir_have r)) (ic_input c) (ir_next r) (ir_have r) 0 0 ltac:(lia) ltac:(lia) HAV ltac:(lia)) as SR.
      pose proof (scan_snd_range (Z.to_nat (ir_have r)) (ic_input c) (ir_next r) (ir_have r) 0 0 Rin ltac:(lia)) as SN.
      rewrite Z2Nat.id in SR, SN by lia. rewrite ESZ in SR, SN. cbn [fst snd] in SR, SN.
      eapply evt_cut.
      { eapply (nm_loop (Z.to_nat (ir_have r)) X s c r (mkSC x5 x6 x7 _ _ x13 _ x15 x16 x17 (wz (il_NI (ix_L X) + ir_next r)) _ x28 x30) _ 0 0);
          [ eapply SLOOP_intro; ired; [ireg .. | exact HMEM] | cbn [sc8]; ireg | cbn [sc27]; ireg | cbn [sc14]; ireg
          | cbn [sc12]; change 4294967295 with (Z.ones 32); rewrite Z.land_ones by lia; rewrite Z.mod_small by lia; apply unsigned_lit; lia
          | reflexivity | lia | lia | lia | exact XO0 | exact HREGS | exact Pin | exact Pin1 | exact Phd ]. }
      cbv zeta. rewrite Z2Nat.id by lia. rewrite ESZ. cbn [fst snd].
      intros ms1 (q1 & HL1 & E8 & E27 & E26').
      unfold zxb in HL1. rewrite (bv8_lit len SN) in HL1.
      exact (nm_tail X s c r q1 copy len ms1 HL1 E8 E27 E26' SR SN XO0 HREGS HP HM).
Qed.

(** the NAME arm from its dispatch entry, at PATGz *)
Lemma arm_NAME_okz : forall flush, arm_stmtz flush NAME PC_NAME arm_NAME.
Proof.
  intros flush X [s c r] x12 ms _ HL XO HW _ HP HM.
  pose proof HW as (HCORE & HREGS & _). cbn [w_s w_c w_r] in *.
  destruct HL as (x5 & x6 & x7 & x13 & x14 & x15 & x16 & x17 & x27 & x28 & x30 & m & -> & HMEM). cbn [w_s w_c w_r] in *.
  eapply (nm_core X s c r (mkSC x5 x6 x7 (wz (-3)) x12 x13 x14 x15 x16 x17 (wz (il_NI (ix_L X) + ir_next r)) x27 x28 x30));
    [eapply ILOOPg_intro; ired; [ireg .. | exact HMEM] | reflexivity | exact XO | exact HREGS | exact HP | exact HM].
Qed.
