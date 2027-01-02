(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* W5N (                  , N6: gzip and auto-detect). NEW. inflate's FLAGS arm on rt292, at PATGz:
   -        : bits > 15 cannot happen (PATGz: FLAGS has 0 or 8 bits);        ..       : NEEDBITS 16 (a2 = bits,
     a4 = next; the leave is        ), so it ends at exactly 16 bits and hold < 2^16;
   -         (fl_ck): flags := hold (sw); method byte not 8: BAD unknown compression method (       ); flags & 0xe000:
     BAD unknown header flags set (       ); both through         (msg, mode BAD) to the dispatch;
   -        : state->head is NULL; with the header crc on (hold & 0x200, wrap & 4), CRC2 of hold at sp + 116;
   -         (fl_fin): INITBITS, mode := TIME, into TIME's NEEDBITS 32 loop entry (       , Zn_infl_a_time.tm_lp).
   The model: Zn_gzh_model.arm_FLAGS_* . The crc's model list becomes the machine's by rewrite (icrc32_upd_eq). *)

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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5N.P.Zn_infl_a_exlen.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5N.P.Zn_infl_a_time.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5N.P.Zg_infl_a_term.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZL2C.Crc32Iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZL2W.RtImage.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.WalkStore.
Local Notation psegs := RtImage.rt_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).

Definition PC_FL_NB : Z := (symaddr (Symbols.Plain.s_inflate + 0x348)%Z).
Definition PC_FL_L : Z := (symaddr (Symbols.Plain.s_inflate + 0x350)%Z).
Definition PC_FL_C : Z := (symaddr (Symbols.Plain.s_inflate + 0x384)%Z).
Definition PC_FL_F : Z := (symaddr (Symbols.Plain.s_inflate + 0xd20)%Z).

Lemma fl_loop : forall f X s c r q ms,
  ILOOPg X (mkW s c r) PC_FL_L q ms -> sc12 q = wz (ir_bits r) -> sc14 q = wz (il_NI (ix_L X) + ir_next r) ->
  sc26 q = wz (il_NI (ix_L X) + ir_next r) ->
  ix_ok X -> REGS c r -> ic_input c = ix_input X -> arr_len (ix_input X) < 2^31 -> ir_bits r < 16 -> 16 <= ir_bits r + 8 * Z.of_nat f ->
  evt psegs (NBG X s c (NEEDBITS_k f 16 (mkW s c r)) PC_FL_C (fun r1 q1 => sc26 q1 = wz (il_NI (ix_L X) + ir_next r1))) ms.
Proof.
  induction f as [|f IH]; intros X s c r [x5 x6 x7 x8 x12 x13 x14 x15 x16 x17 x26 x27 x28 x30] ms HL E12 E14 E26 XO HREGS Pin Pin1 HB Hf.
  { exfalso. cbn [Z.of_nat] in Hf. lia. }
  destruct HL as (m & -> & HMEM). cbn [w_s w_c w_r sc5 sc6 sc7 sc8 sc12 sc13 sc14 sc15 sc16 sc17 sc26 sc27 sc28 sc30] in *. subst x12 x14 x26.
  pose proof HMEM as ((jf & FRM) & _ & _ & IN & _ & MI & _). unfold iin in IN. unfold iframe_cells in FRM. cbn [w_r] in FRM.
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  pose proof (Rin (ir_next r)) as RBy. pose proof (REGS_hold64 c r HREGS) as RH64.
  assert (HAV : ir_have r < 2^31) by (rewrite Pin in Rnh; lia).
  unfold PC_FL_L. ix_open XO.
  zs. br_cases K.
  - assert (NXT : 0 <= ir_next r < arr_len (ix_input X)) by (rewrite <- Pin; lia).
    destruct (pull_step c r r HREGS (proj1 RB) (pulled_refl r Rh (conj RB RH)) ltac:(lia) ltac:(lia)) as (HREGS1 & HPL1 & E1 & E2 & E5 & E6 & E3 & E4 & E7 & E8 & E9 & RH1).
    do 2 zs.
    pose proof (u8ro_read psegs _ _ _ (ir_next r) _ (wa (il_NI (ix_L X) + ir_next r)) IN (av8_nth _ _ _ NXT) ltac:(lia) eq_refl) as RD.
    zs. clear RD. do 8 zs. rewrite <- Pin. rewrite !pull_shift by lia. br_cases K3.
    + rewrite (NB_pull f 16 s c r) by lia.
      eapply IH; [ eapply ILOOPg_intro; ired; [ireg .. |] | cbn [sc12]; rewrite E6; ireg | cbn [sc14]; rewrite E1; ireg | cbn [sc26]; rewrite E1; ireg
                 | exact XO | exact HREGS1 | exact Pin | exact Pin1 | rewrite E6; lia | rewrite E6; rewrite Nat2Z.inj_succ in Hf; lia ].
      eapply IMEM_regs; [exact HMEM| symmetry; assumption..].
    + rewrite (NB_pull f 16 s c r) by lia. rewrite (NB_done f 16 s c (RefInflateArmLib.pullr c r)) by (rewrite E6; lia).
      apply evt_done. left. eexists (RefInflateArmLib.pullr c r), _. split; [reflexivity|]. split.
      * eapply ILOOPg_intro; ired; [ireg .. |]. eapply IMEM_regs; [exact HMEM| symmetry; assumption..].
      * cbn [sc26]. rewrite E1. ireg.
  - (* have 0: the leave (                        := a4) *)
    rewrite (NB_dry f 16 s c r) by lia.
    do 4 zs.
    apply evt_done. right. exists r. split; [reflexivity|].
    eapply ILEAVE_intro; ired; [ireg .. |]. eapply IMEML_of_IMEM; [exact HMEM| reflexivity..].
Qed.

Lemma fl_nb16 : forall X s c r q ms,
  ILOOPg X (mkW s c r) PC_FL_NB q ms -> sc26 q = wz (il_NI (ix_L X) + ir_next r) ->
  ix_ok X -> REGS c r -> ic_input c = ix_input X -> arr_len (ix_input X) < 2^31 -> ir_bits r < 16 ->
  evt psegs (NBG X s c (NEEDBITS 16 (mkW s c r)) PC_FL_C (fun r1 q1 => sc26 q1 = wz (il_NI (ix_L X) + ir_next r1))) ms.
Proof.
  intros X s c r [x5 x6 x7 x8 x12 x13 x14 x15 x16 x17 x26 x27 x28 x30] ms HL E26 XO HREGS Pin Pin1 HB.
  destruct HL as (m & -> & HMEM). cbn [w_s w_c w_r sc5 sc6 sc7 sc8 sc12 sc13 sc14 sc15 sc16 sc17 sc26 sc27 sc28 sc30] in *. subst x26.
  pose proof HMEM as ((jf & FRM) & _). unfold iframe_cells in FRM. cbn [w_r] in FRM.
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  unfold PC_FL_NB. ix_open XO. rewrite NB_top.
  do 2 zs.
  eapply (fl_loop 8%nat X s c r (mkSC x5 x6 x7 x8 (wz (ir_bits r)) x13 (wz (il_NI (ix_L X) + ir_next r)) x15 x16 x17 (wz (il_NI (ix_L X) + ir_next r)) x27 x28 x30));
    [ eapply ILOOPg_intro; ired; [ireg .. | exact HMEM] | reflexivity | reflexivity | reflexivity | exact XO
    | exact HREGS | exact Pin | exact Pin1 | lia | cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia ].
Qed.

Local Ltac close_mem jf FRM STK ZS GA GT Gl Gw Gc Gwin ARRS LAY IN OUT MU WM :=
  apply IMEM_intro; inorm;
  [ exists jf; exact FRM | exact STK
  | eexists _, _, _, _, _; unfold izs_call_cells, izs_priv_cells, Z_ZCALLOC, Z_ZCFREE; cbn [app]; inorm; close_cells ZS
  | constructor; inorm; [unfold isA, isA_cells; inorm; close_cells GA| exact GT| exact Gl| exact Gw| exact Gc| exact Gwin| exact ARRS| exact LAY]
  | exact IN | unfold iout; exact OUT | eassumption | exact MU | exact WM ].

(** from        : INITBITS, mode := TIME, into TIME's loop entry (       ). s is the state with flags := hold and the
    check FLAGS's crc left; its PATGz is stated at mode TIME (at FLAGS it would need 0 / 8 bits) *)
Lemma fl_fin : forall X s c r q ms,
  ILOOPg X (mkW s c r) PC_FL_F q ms -> sc26 q = wz (il_NI (ix_L X) + ir_next r) ->
  ix_ok X -> REGS c r -> PATGz X (mkW (iset_mode s TIME) c r) -> 0 <= is_length s < 2^32 ->
  evt psegs (fun ms' => IPOST X (arm_TIME (mkW (iset_mode s TIME) c (irset_bits (irset_hold r 0) 0))) ms'
                        /\ LINV X (wof (arm_TIME (mkW (iset_mode s TIME) c (irset_bits (irset_hold r 0) 0))))) ms.
Proof.
  intros X s c r [x5 x6 x7 x8 x12 x13 x14 x15 x16 x17 x26 x27 x28 x30] ms HL E26 XO HREGS HP HLEN.
  pose proof HP as (P1 & Pwb & Phd & P4 & P5 & P6 & P7 & P8 & Pwin & Pin & Pin1 & Pout & Pout1 & [PL PHD] & POB). cbn [w_s w_c w_r] in *.
  (* the facts about s itself (the window transport after the mode store looks for is_window_blk s) *)
  ired_in P1. ired_in Pwb. ired_in Phd. ired_in P4. ired_in P5. ired_in P6. ired_in Pwin. ired_in PL. ired_in PHD.
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  assert (REGS0 : REGS c (irset_bits (irset_hold r 0) 0)).
  { unfold REGS, HB. ired. change (2 ^ 0) with 1.
    split; [exact Rn|]. split; [exact Rh|]. split; [exact Rnh|]. split; [exact Rp|]. split; [exact Rl|]. split; [exact Rpl|].
    split; [lia|]. split; [exact Rin|]. split; [exact Rli| exact Rlo]. }
  assert (HP0 : PATGz X (mkW (iset_mode s TIME) c (irset_bits (irset_hold r 0) 0)))
    by (eapply PATGz_regs; [exact HP| reflexivity| reflexivity| reflexivity| intros E; discriminate E]).
  pose proof XO as XO0.
  destruct HL as (m & -> & HMEM). cbn [w_s w_c w_r sc5 sc6 sc7 sc8 sc12 sc13 sc14 sc15 sc16 sc17 sc26 sc27 sc28 sc30] in *. subst x26.
  pose proof HMEM as ((jf & FRM) & STK & [ZS ST] & IN & OUT & MI & MU & WM). unfold iframe_cells in FRM. cbn [w_r] in FRM.
  unfold iin in IN. unfold iout in OUT. unfold ix_W in MU.
  ix_open XO.
  pose proof (av8_zlength (ix_input X) (arr_len (ix_input X)) ltac:(lia)) as LIN.
  pose proof (iout_bytes_length (ix_rest0 X) c (ir_put r) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  open_IST ST. open_isA GA. open_izs ZS. cbn [w_s w_c w_r] in *. ifineS m.
  unfold PC_FL_F. do 4 zs.
  itr_groups MUf WMf.
  eapply (tm_lp X (iset_mode s TIME) c (irset_bits (irset_hold r 0) 0) (mkSC _ _ _ _ _ _ _ _ _ _ _ _ _ _)).
  - eapply ILOOPg_intro; ired; [ireg .. |]. close_mem jf FRM STK ZS GA GT Gl Gw Gc Gwin ARRS LAY IN OUT MU WM.
  - cbn [sc26]. ireg.
  - exact XO0.
  - exact REGS0.
  - exact HP0.
  - reflexivity.
  - exact HLEN.
  - cbn [ir_bits irset_bits irset_hold]. lia.
Qed.

(** past NEEDBITS 16 (exactly 16 bits) *)
Definition fl_res (s : inflate_state) (c : icall) (r1 : iregs) : ares unit :=
  if negb (Z.land (swrap32 (ir_hold r1)) 255 =? Z_DEFLATED)
  then ARun tt (mkW (iset_mode (fl_s1 s (ir_hold r1)) BAD) (icset_msg c MSG_unknown_compression_method) r1)
  else if negb (Z.land (swrap32 (ir_hold r1)) 57344 =? 0)
  then ARun tt (mkW (iset_mode (fl_s1 s (ir_hold r1)) BAD) (icset_msg c MSG_unknown_header_flags_set) r1)
  else arm_TIME (mkW (iset_mode (fl_s2 s (ir_hold r1)) TIME) c (irset_bits (irset_hold r1 0) 0)).

Lemma arm_FLAGS_res : forall s c r r1, NEEDBITS 16 (mkW s c r) = ARun tt (mkW s c r1) -> arm_FLAGS (mkW s c r) = fl_res s c r1.
Proof.
  intros s c r r1 HN. unfold fl_res.
  destruct (Z.eqb_spec (Z.land (swrap32 (ir_hold r1)) 255) Z_DEFLATED) as [M|M]; cbn [negb].
  - destruct (Z.eqb_spec (Z.land (swrap32 (ir_hold r1)) 57344) 0) as [F|F]; cbn [negb].
    + apply arm_FLAGS_run; assumption.
    + apply arm_FLAGS_bad2; assumption.
  - apply arm_FLAGS_bad1; assumption.
Qed.

(** from         past NEEDBITS 16 (hold < 2^16): the method byte, the reserved flags, then the header crc and fl_fin.
    r0 is a register file at which PATGz holds (the pre-NEEDBITS one; at FLAGS r itself has 16 bits) *)
Lemma fl_ck : forall X s c r0 r q ms,
  ILOOPg X (mkW s c r) PC_FL_C q ms -> sc26 q = wz (il_NI (ix_L X) + ir_next r) ->
  ix_ok X -> REGS c r -> PATGz X (mkW s c r0) -> ir_put r = ir_put r0 -> ir_out r = ir_out r0 -> ir_left r = ir_left r0 ->
  is_mode s = FLAGS -> 0 <= is_length s < 2^32 -> ir_hold r < 65536 ->
  evt psegs (fun ms' => IPOST X (fl_res s c r) ms' /\ LINV X (wof (fl_res s c r))) ms.
Proof.
  intros X s c r0 r [x5 x6 x7 x8 x12 x13 x14 x15 x16 x17 x26 x27 x28 x30] ms HL E26 XO HREGS HP EPUT EOUT ELEFT HM HLEN HH.
  pose proof HP as (P1 & Pwb & Phd & P4 & P5 & P6 & P7 & P8 & Pwin & Pin & Pin1 & Pout & Pout1 & [PL PHD] & POB). cbn [w_s w_c w_r] in *.
  rewrite <- EPUT in P7. rewrite <- EOUT, <- ELEFT in P8.
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  pose proof (REGS_hold64 c r HREGS) as RH64.
  assert (HAV : ir_have r < 2^31) by (rewrite Pin in Rnh; lia).
  assert (HISR : ISR s) by (split; assumption).
  assert (W4 : Z.land (is_wrap s) 4 = 4) by (destruct P1 as [E|E]; rewrite E; reflexivity).
  assert (SW : swrap32 (ir_hold r) = ir_hold r) by (apply swrap32_id; lia).
  assert (L255 : 0 <= Z.land (ir_hold r) 255 < 256) by exact (wrap8_range (ir_hold r)).
  unfold fl_res, fl_s2, fl_s1. rewrite !SW.
  pose proof XO as XO0.
  destruct HL as (m & -> & HMEM). cbn [w_s w_c w_r sc5 sc6 sc7 sc8 sc12 sc13 sc14 sc15 sc16 sc17 sc26 sc27 sc28 sc30] in *. subst x26.
  pose proof HMEM as ((jf & FRM) & STK & [ZS ST] & IN & OUT & MI & MU & WM). unfold iframe_cells in FRM. cbn [w_r] in FRM.
  unfold iin in IN. unfold iout in OUT. unfold ix_W in MU.
  ix_open XO.
  pose proof (av8_zlength (ix_input X) (arr_len (ix_input X)) ltac:(lia)) as LIN.
  pose proof (iout_bytes_length (ix_rest0 X) c (ir_put r) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  open_IST ST. open_isA GA. open_izs ZS. cbn [w_s w_c w_r] in *. ifineS m.
  unfold PC_FL_C. zs. zs. zs. zs.
  br_cases KM; rewrite ?unsigned_lit in KM by lia.
  - (* the method byte is not 8: BAD unknown compression method (       ,        , back to the dispatch) *)
    replace (Z.land (ir_hold r) 255 =? Z_DEFLATED) with false by (symmetry; apply Z.eqb_neq; unfold Z_DEFLATED; exact KM).
    cbn [negb].
    do 9 zs.
    itr_groups MUf WMf.
    apply evt_done. split.
    + cbn [IPOST]. eexists. eapply ILOOP_intro; ired; [ireg .. |].
      close_mem jf FRM STK ZS GA GT Gl Gw Gc Gwin ARRS LAY IN OUT MU WM.
    + cbn [wof]. right; right.
      eapply PATGz_step; [exact HP| reflexivity| reflexivity| reflexivity| right; reflexivity| right; left; reflexivity| exact P6
        | reflexivity| reflexivity| reflexivity| exact EPUT| reflexivity| exact EOUT| exact ELEFT| exact HISR].
  - replace (Z.land (ir_hold r) 255 =? Z_DEFLATED) with true by (symmetry; apply Z.eqb_eq; unfold Z_DEFLATED; exact KM).
    cbn [negb].
    pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.SymEx2Expr.land_upper (ir_hold r)
      57344 ltac:(lia)) as L57.
    pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.SymEx2Expr.land_upper (ir_hold r)
      512 ltac:(lia)) as L512r.
    zs. zs. zs.
    br_cases KF; rewrite ?unsigned_lit in KF by lia.
    + (* no reserved flags: state->head is NULL (       ), then the header crc (hold & 0x200, wrap & 4) *)
      replace (Z.land (ir_hold r) 57344 =? 0) with true by (symmetry; apply Z.eqb_eq; exact KF).
      cbn [negb].
      assert (GZH : GZF (ir_hold r)).
      { unfold GZF. split; [|split; [exact KM| exact KF]].
        destruct (Z.eq_dec (ir_hold r) 0) as [E|E]; [rewrite E in KM; discriminate KM| lia]. }
      unfold hcrc_on.
      change (is_flags (iset_flags s (ir_hold r))) with (ir_hold r).
      change (is_wrap (iset_flags s (ir_hold r))) with (is_wrap s).
      rewrite W4.
      assert (L512 : Z.land (ir_hold r) 512 = 0 \/ Z.land (ir_hold r) 512 = 512)
        by (rewrite (land_pow2' (ir_hold r) 9 512) by (reflexivity || lia); destruct (Z.testbit (ir_hold r) 9); auto).
      zs. rewrite Phd. zs. try br_true.
      zs.
      destruct L512 as [H0|H1].
      * (* no header crc: on to         *)
        rewrite H0. cbn [Z.eqb negb andb]. zs. try br_true.
        itr_groups MUf WMf.
        eapply (fl_fin X (iset_flags s (ir_hold r)) c r (mkSC _ _ _ _ _ _ _ _ _ _ _ _ _ _)).
        -- eapply ILOOPg_intro; ired; [ireg .. |]. close_mem jf FRM STK ZS GA GT Gl Gw Gc Gwin ARRS LAY IN OUT MU WM.
        -- cbn [sc26]. ireg.
        -- exact XO0.
        -- exact HREGS.
        -- eapply PATGz_step; [exact HP| reflexivity| reflexivity| reflexivity| left; unfold TIME, FLAGS, HCRC; cbn; lia
             | right; right; exact GZH| exact P6
             | reflexivity| reflexivity| reflexivity| exact EPUT| reflexivity| exact EOUT| exact ELEFT| exact HISR].
        -- exact HLEN.
      * (* the header crc (wrap & 4 is on): CRC2 of hold at sp + 116 (       ..       ) *)
        rewrite H1. cbn [Z.eqb negb andb]. zs. try br_false.
        rd_sub GA 16%nat 0%nat 1%nat. zs. clear RD.
        zs. rewrite zx8_lit by lia. rewrite (Z.mod_small (is_wrap s) (2^8)) by lia. rewrite W4. zs. try br_false.
        zs. zs.
        zs. rewrite le1_wz_any. mem_after_store.   (* sb s6,116(sp) *)
        zs. rewrite le1_wz_any. mem_after_store.   (* sb a1,117(sp) *)
        zs. zs. zs. zs.   (* add a1,sp,116; li a2,2; mv s0,ra; jal crc32 *)
        assert (E224 : bv_unsigned (wz (bv_unsigned (ix_sp X) + -224)) = bv_unsigned (ix_sp X) + -224) by (apply unsigned_lit; lia). rewrite ?E224.
        rd_sub FRM 116%nat 0%nat 1%nat. rename RD into RD0. rd_sub FRM 117%nat 0%nat 1%nat. rename RD into RD1.
        pose proof (bytes_at_rd2 _ (bv_unsigned (ix_sp X) + -224) 116 _ _ ltac:(lia) ltac:(lia) RD0 RD1) as BY. rewrite ?E224.
        replace (bv_unsigned (ix_sp X) + -224 + 116) with (bv_unsigned (ix_sp X) + -108) in BY by lia.
        lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
          eapply evt_cut;
          [ eapply crc32_callK with (d := [Z_to_bv 8 (ir_hold r); Z_to_bv 8 (Z.shiftr (ir_hold r) 8)]);
              [lia| lia| cbn [length Z.of_nat Pos.of_succ_nat Pos.succ]; lia| cbn [length Z.of_nat Pos.of_succ_nat Pos.succ]; lia| exact BY
              | eassumption| rewrite E224; exact STK| rewrite E224; lia| rewrite E224; lia
              | right; rewrite E224; lia| reflexivity| reflexivity]
          | cbv beta; unfold crc32_postS; rewrite ?E224; post_call psegs mm ] end.
        try clear STK. match goal with H : stk psegs _ (ix_lo X) _ |- _ => rename H into STK end.
        lazymatch goal with |- context [DeflateLz.crc32_upd ?k ?l] =>
          replace (DeflateLz.crc32_upd k l) with (DeflateLz.crc32_upd k [wrap8 (ir_hold r); wrap8 (Z.shiftr (ir_hold r) 8)])
            by (cbn [map]; rewrite !byte_wrap8; reflexivity) end.
        do 7 zs.
        frame_merge4 FRM.
        itr_groups MUf WMf.
        rewrite icrc32_upd_eq.
        eapply (fl_fin X (iset_check (iset_flags s (ir_hold r)) (DeflateLz.crc32_upd (is_check s) [wrap8 (ir_hold r); wrap8 (Z.shiftr (ir_hold r) 8)])) c r
                  (mkSC _ _ _ _ _ _ _ _ _ _ _ _ _ _)).
        -- eapply ILOOPg_intro; ired; [ireg .. |].
           apply IMEM_intro; inorm;
             [ eexists; exact FRM | exact STK
             | eexists _, _, _, _, _; unfold izs_call_cells, izs_priv_cells, Z_ZCALLOC, Z_ZCFREE; cbn [app]; inorm; close_cells ZS
             | constructor; inorm; [unfold isA, isA_cells; inorm; close_cells GA| exact GT| exact Gl| exact Gw| exact Gc| exact Gwin| exact ARRS| exact LAY]
             | exact IN | unfold iout; exact OUT | eassumption | exact MU | exact WM ].
        -- cbn [sc26]. ireg.
        -- exact XO0.
        -- exact HREGS.
        -- eapply PATGz_step; [exact HP| reflexivity| reflexivity| reflexivity| left; unfold TIME, FLAGS, HCRC; cbn; lia
             | right; right; exact GZH|
             | reflexivity| reflexivity| reflexivity| exact EPUT| reflexivity| exact EOUT| exact ELEFT| exact HISR].
           cbn [is_check iset_mode iset_check iset_flags].
           apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.FillWinModel.crc32_upd_range.
             intros b Hb. destruct Hb as [<-|[<-|[]]]; apply wrap8_range.
        -- cbn [is_length iset_check iset_flags]. exact HLEN.
    + (* reserved flags set: BAD unknown header flags set (       ,        , back to the dispatch) *)
      replace (Z.land (ir_hold r) 57344 =? 0) with false by (symmetry; apply Z.eqb_neq; exact KF).
      cbn [negb].
      do 9 zs.
      itr_groups MUf WMf.
      apply evt_done. split.
      * cbn [IPOST]. eexists. eapply ILOOP_intro; ired; [ireg .. |].
        close_mem jf FRM STK ZS GA GT Gl Gw Gc Gwin ARRS LAY IN OUT MU WM.
      * cbn [wof]. right; right.
        eapply PATGz_step; [exact HP| reflexivity| reflexivity| reflexivity| right; reflexivity| right; left; reflexivity| exact P6
          | reflexivity| reflexivity| reflexivity| exact EPUT| reflexivity| exact EOUT| exact ELEFT| exact HISR].
Qed.

(** from the NEEDBITS 16 loop's entry        , at PATGz (FLAGS: 0 or 8 bits) *)
Lemma fl_lp : forall X s c r q ms,
  ILOOPg X (mkW s c r) PC_FL_NB q ms -> sc26 q = wz (il_NI (ix_L X) + ir_next r) ->
  ix_ok X -> REGS c r -> PATGz X (mkW s c r) -> is_mode s = FLAGS -> 0 <= is_length s < 2^32 ->
  evt psegs (fun ms' => IPOST X (arm_FLAGS (mkW s c r)) ms' /\ LINV X (wof (arm_FLAGS (mkW s c r)))) ms.
Proof.
  intros X s c r q ms HL E26 XO HREGS HP HM HLEN.
  pose proof HP as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Pin & Pin1 & _ & _ & _ & _ & PFB). cbn [w_s w_c w_r] in *.
  assert (HB : ir_bits r = 0 \/ ir_bits r = 8) by exact (PFB HM).
  eapply evt_cut.
  { exact (fl_nb16 X s c r q ms HL E26 XO HREGS Pin Pin1 ltac:(lia)). }
  intros ms1 [(r1 & q1 & EN & HJ & E26')|(r1 & EN & HLV)].
  2:{ rewrite (arm_FLAGS_leave s c r _ EN). apply evt_done. split; [exact HLV|]. cbn [wof]. right; right.
      destruct (NBG_leave_facts c 16 s r r1 HREGS ltac:(lia) EN) as (_ & HPL & HB1 & _).
      eapply PATGz_pulled16; [exact HP| exact HPL| exact HB1]. }
  rewrite (arm_FLAGS_res s c r r1 EN).
  destruct (NEEDBITS_spec c 16 s r HREGS ltac:(lia)) as [(r' & EN' & HREGS1 & HPL & HB16 & HB24)|(r' & EN' & _)]; [|rewrite EN in EN'; discriminate EN'].
  rewrite EN in EN'. injection EN' as <-.
  destruct HPL as (k & Hk & _ & _ & _ & EB & _ & HH & EPUT & ELEFT & _ & EOUT & _).
  assert (B16 : ir_bits r1 = 16) by lia.
  assert (HH16 : ir_hold r1 < 65536) by (rewrite B16 in HH; change (2^16) with 65536 in HH; lia).
  exact (fl_ck X s c r r1 q1 ms1 HJ E26' XO HREGS1 HP EPUT EOUT ELEFT HM HLEN HH16).
Qed.

(** the FLAGS arm from its dispatch entry, at PATGz *)
Lemma arm_FLAGS_okz : forall flush, arm_stmtz flush FLAGS PC_FLAGS arm_FLAGS.
Proof.
  intros flush X [s c r] x12 ms _ HL XO HW _ HP HM.
  pose proof HW as (HCORE & HREGS & _). cbn [w_s w_c w_r] in *.
  assert (HLEN : 0 <= is_length s < 2^32) by (destruct HCORE as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & H); exact H).
  pose proof HP as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & PFB). cbn [w_s w_c w_r] in *.
  assert (HB : ir_bits r = 0 \/ ir_bits r = 8) by exact (PFB HM).
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  destruct HL as (x5 & x6 & x7 & x13 & x14 & x15 & x16 & x17 & x27 & x28 & x30 & m & -> & HMEM). cbn [w_s w_c w_r] in *.
  unfold PC_FLAGS. zs. zs. br_cases KB; rewrite ?unsigned_lit in KB by lia.
  - (* 15 < bits: not at FLAGS *)
    exfalso. lia.
  - eapply (fl_lp X s c r (mkSC x5 x6 x7 (wz (-3)) _ x13 x14 x15 x16 x17 (wz (il_NI (ix_L X) + ir_next r)) x27 x28 x30));
      [eapply ILOOPg_intro; ired; [ireg .. | exact HMEM] | reflexivity | exact XO | exact HREGS | exact HP | exact HM | exact HLEN].
Qed.

(** BAD at PATGz: Zg_infl_a_term.arm_BAD_ok's walk *)
Lemma arm_BAD_okz : forall flush, arm_stmtz flush BAD PC_BAD arm_BAD.
Proof.
  intros flush X [s c r] x12 ms _ HL XO HW _ HP HM. rewrite arm_BAD_eq.
  destruct HL as (x5 & x6 & x7 & x13 & x14 & x15 & x16 & x17 & x27 & x28 & x30 & m & -> & HMEM). cbn [w_s w_c w_r] in *.
  apply evt_done. split; [| cbn [wof]; right; right; exact HP].
  cbn [IPOST]. eapply ILEAVE_intro; ired; try ireg.
  eapply IMEML_of_IMEM; [exact HMEM| reflexivity..].
Qed.
