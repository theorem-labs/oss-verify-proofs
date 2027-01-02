(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* W5N (                  , N6: gzip and auto-detect). NEW. inflate's OS arm on rt292, at PATGz:
   -        : bits <= 15 go to the NEEDBITS 16 loop (       ), else the tail (       );
   -        ..       : NEEDBITS 16 (a3 = bits, a4 = next; the leave is        );
   -        : state->head is NULL; with the header crc on (flags byte 1 bit 1, wrap & 4), CRC2 of hold at sp + 116;
   -         (os_fin): INITBITS, mode := EXLEN, and EXLEN's own test of FEXTRA: on goes to EXLEN's loop entry
     (       , Zn_infl_a_exlen.exlen_lp), off to         (exlen_skip).
   TIME's tail falls into         (os_lp). The model: Zn_gzh_model.arm_OS_* . The crc's list is concrete, so the
   model's icrc32_upd becomes the machine's DeflateLz.crc32_upd by rewrite (Zn_infl_a_exlen.icrc32_upd_eq), never by
   conversion. *)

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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5N.P.Zn_infl_a_extra.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5N.P.Zn_infl_a_exlen.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZL2C.Crc32Iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZL2W.RtImage.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.WalkStore.
Local Notation psegs := RtImage.rt_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).

Definition PC_OS_NB : Z := (symaddr (Symbols.Plain.s_inflate + 0xde8)%Z).
Definition PC_OS_L : Z := (symaddr (Symbols.Plain.s_inflate + 0xdf0)%Z).
Definition PC_OS_T : Z := (symaddr (Symbols.Plain.s_inflate + 0xe20)%Z).
Definition PC_OS_F : Z := (symaddr (Symbols.Plain.s_inflate + 0xe8c)%Z).

Lemma os_loop : forall f X s c r q ms,
  ILOOPg X (mkW s c r) PC_OS_L q ms -> sc13 q = wz (ir_bits r) -> sc14 q = wz (il_NI (ix_L X) + ir_next r) ->
  sc26 q = wz (il_NI (ix_L X) + ir_next r) ->
  ix_ok X -> REGS c r -> ic_input c = ix_input X -> arr_len (ix_input X) < 2^31 -> ir_bits r < 16 -> 16 <= ir_bits r + 8 * Z.of_nat f ->
  evt psegs (NBG X s c (NEEDBITS_k f 16 (mkW s c r)) PC_OS_T (fun r1 q1 => sc26 q1 = wz (il_NI (ix_L X) + ir_next r1))) ms.
Proof.
  induction f as [|f IH]; intros X s c r [x5 x6 x7 x8 x12 x13 x14 x15 x16 x17 x26 x27 x28 x30] ms HL E13 E14 E26 XO HREGS Pin Pin1 HB Hf.
  { exfalso. cbn [Z.of_nat] in Hf. lia. }
  destruct HL as (m & -> & HMEM). cbn [w_s w_c w_r sc5 sc6 sc7 sc8 sc12 sc13 sc14 sc15 sc16 sc17 sc26 sc27 sc28 sc30] in *. subst x13 x14 x26.
  pose proof HMEM as ((jf & FRM) & _ & _ & IN & _ & MI & _). unfold iin in IN. unfold iframe_cells in FRM. cbn [w_r] in FRM.
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  pose proof (Rin (ir_next r)) as RBy. pose proof (REGS_hold64 c r HREGS) as RH64.
  assert (HAV : ir_have r < 2^31) by (rewrite Pin in Rnh; lia).
  unfold PC_OS_L. ix_open XO.
  zs. br_cases K.
  - (* have 0: the leave (       : s10 := a4) *)
    rewrite (NB_dry f 16 s c r) by lia.
    do 3 zs.
    apply evt_done. right. exists r. split; [reflexivity|].
    eapply ILEAVE_intro; ired; [ireg .. |]. eapply IMEML_of_IMEM; [exact HMEM| reflexivity..].
  - assert (NXT : 0 <= ir_next r < arr_len (ix_input X)) by (rewrite <- Pin; lia).
    destruct (pull_step c r r HREGS (proj1 RB) (pulled_refl r Rh (conj RB RH)) ltac:(lia) ltac:(lia)) as (HREGS1 & HPL1 & E1 & E2 & E5 & E6 & E3 & E4 & E7 & E8 & E9 & RH1).
    do 2 zs.
    pose proof (u8ro_read psegs _ _ _ (ir_next r) _ (wa (il_NI (ix_L X) + ir_next r)) IN (av8_nth _ _ _ NXT) ltac:(lia) eq_refl) as RD.
    zs. clear RD. do 8 zs. rewrite <- Pin. rewrite !pull_shift by lia. br_cases K3.
    + rewrite (NB_pull f 16 s c r) by lia.
      eapply IH; [ eapply ILOOPg_intro; ired; [ireg .. |] | cbn [sc13]; rewrite E6; ireg | cbn [sc14]; rewrite E1; ireg | cbn [sc26]; rewrite E1; ireg
                 | exact XO | exact HREGS1 | exact Pin | exact Pin1 | rewrite E6; lia | rewrite E6; rewrite Nat2Z.inj_succ in Hf; lia ].
      eapply IMEM_regs; [exact HMEM| symmetry; assumption..].
    + rewrite (NB_pull f 16 s c r) by lia. rewrite (NB_done f 16 s c (RefInflateArmLib.pullr c r)) by (rewrite E6; lia).
      apply evt_done. left. eexists (RefInflateArmLib.pullr c r), _. split; [reflexivity|]. split.
      * eapply ILOOPg_intro; ired; [ireg .. |]. eapply IMEM_regs; [exact HMEM| symmetry; assumption..].
      * cbn [sc26]. rewrite E1. ireg.
Qed.

Lemma os_nb16 : forall X s c r q ms,
  ILOOPg X (mkW s c r) PC_OS_NB q ms -> sc26 q = wz (il_NI (ix_L X) + ir_next r) ->
  ix_ok X -> REGS c r -> ic_input c = ix_input X -> arr_len (ix_input X) < 2^31 -> ir_bits r < 16 ->
  evt psegs (NBG X s c (NEEDBITS 16 (mkW s c r)) PC_OS_T (fun r1 q1 => sc26 q1 = wz (il_NI (ix_L X) + ir_next r1))) ms.
Proof.
  intros X s c r [x5 x6 x7 x8 x12 x13 x14 x15 x16 x17 x26 x27 x28 x30] ms HL E26 XO HREGS Pin Pin1 HB.
  destruct HL as (m & -> & HMEM). cbn [w_s w_c w_r sc5 sc6 sc7 sc8 sc12 sc13 sc14 sc15 sc16 sc17 sc26 sc27 sc28 sc30] in *. subst x26.
  pose proof HMEM as ((jf & FRM) & _). unfold iframe_cells in FRM. cbn [w_r] in FRM.
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  unfold PC_OS_NB. ix_open XO. rewrite NB_top.
  do 2 zs.
  eapply (os_loop 8%nat X s c r (mkSC x5 x6 x7 x8 x12 (wz (ir_bits r)) (wz (il_NI (ix_L X) + ir_next r)) x15 x16 x17 (wz (il_NI (ix_L X) + ir_next r)) x27 x28 x30));
    [ eapply ILOOPg_intro; ired; [ireg .. | exact HMEM] | reflexivity | reflexivity | reflexivity | exact XO
    | exact HREGS | exact Pin | exact Pin1 | lia | cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia ].
Qed.

Local Ltac close_mem jf FRM STK ZS GA GT Gl Gw Gc Gwin ARRS LAY IN OUT MU WM :=
  apply IMEM_intro; inorm;
  [ exists jf; exact FRM | exact STK
  | eexists _, _, _, _, _; unfold izs_call_cells, izs_priv_cells, Z_ZCALLOC, Z_ZCFREE; cbn [app]; inorm; close_cells ZS
  | constructor; inorm; [unfold isA, isA_cells; inorm; close_cells GA| exact GT| exact Gl| exact Gw| exact Gc| exact Gwin| exact ARRS| exact LAY]
  | exact IN | unfold iout; exact OUT | eassumption | exact MU | exact WM ].

(** from        : INITBITS, mode := EXLEN, and FEXTRA: EXLEN's loop entry (       ) or its skip (       ). s is the
    state with the check OS's crc left *)
Lemma os_fin : forall X s c r q ms,
  ILOOPg X (mkW s c r) PC_OS_F q ms -> sc26 q = wz (il_NI (ix_L X) + ir_next r) ->
  ix_ok X -> REGS c r -> PATGz X (mkW s c r) -> is_mode s = OS -> 0 <= is_length s < 2^32 ->
  evt psegs (fun ms' => IPOST X (arm_EXLEN (mkW (iset_mode s EXLEN) c (irset_bits (irset_hold r 0) 0))) ms'
                        /\ LINV X (wof (arm_EXLEN (mkW (iset_mode s EXLEN) c (irset_bits (irset_hold r 0) 0))))) ms.
Proof.
  intros X s c r [x5 x6 x7 x8 x12 x13 x14 x15 x16 x17 x26 x27 x28 x30] ms HL E26 XO HREGS HP HM HLEN.
  pose proof HP as (P1 & Pwb & Phd & P4 & P5 & P6 & P7 & P8 & Pwin & Pin & Pin1 & Pout & Pout1 & [PL PHD] & POB). cbn [w_s w_c w_r] in *.
  assert (GZ : GZF (is_flags s)) by (destruct P5 as [E|[E|E]]; [rewrite HM in E; discriminate E| rewrite HM in E; discriminate E| exact E]).
  pose proof GZ as (GZ1 & GZ2 & GZ3).
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  assert (HISR : ISR s) by (split; assumption).
  assert (REGS0 : REGS c (irset_bits (irset_hold r 0) 0)).
  { unfold REGS, HB. ired. change (2 ^ 0) with 1.
    split; [exact Rn|]. split; [exact Rh|]. split; [exact Rnh|]. split; [exact Rp|]. split; [exact Rl|]. split; [exact Rpl|].
    split; [lia|]. split; [exact Rin|]. split; [exact Rli| exact Rlo]. }
  assert (L1024 : Z.land (is_flags s) 1024 = 0 \/ Z.land (is_flags s) 1024 = 1024)
    by (rewrite (land_pow2' (is_flags s) 10 1024) by (reflexivity || lia); destruct (Z.testbit (is_flags s) 10); auto).
  pose proof XO as XO0.
  destruct HL as (m & -> & HMEM). cbn [w_s w_c w_r sc5 sc6 sc7 sc8 sc12 sc13 sc14 sc15 sc16 sc17 sc26 sc27 sc28 sc30] in *. subst x26.
  pose proof HMEM as ((jf & FRM) & STK & [ZS ST] & IN & OUT & MI & MU & WM). unfold iframe_cells in FRM. cbn [w_r] in FRM.
  unfold iin in IN. unfold iout in OUT. unfold ix_W in MU.
  ix_open XO.
  pose proof (av8_zlength (ix_input X) (arr_len (ix_input X)) ltac:(lia)) as LIN.
  pose proof (iout_bytes_length (ix_rest0 X) c (ir_put r) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  open_IST ST. open_isA GA. open_izs ZS. cbn [w_s w_c w_r] in *. ifineS m.
  unfold PC_OS_F. do 6 zs. rewrite ?zx32_lit by lia. rewrite ?(Z.mod_small (is_flags s) (2^32)) by lia.
  destruct L1024 as [H0|H1].
  - (* FEXTRA off: EXLEN's skip (       ) *)
    rewrite H0. zs. try br_false.
    itr_groups MUf WMf.
    eapply (exlen_skip X (iset_mode s EXLEN) c (irset_bits (irset_hold r 0) 0) (mkSC _ _ _ _ _ _ _ _ _ _ _ _ _ _)).
    + eapply ILOOPg_intro; ired; [ireg .. |]. close_mem jf FRM STK ZS GA GT Gl Gw Gc Gwin ARRS LAY IN OUT MU WM.
    + cbn [sc26]. ireg.
    + exact XO0.
    + exact REGS0.
    + eapply PATGz_step; [exact HP| reflexivity| reflexivity| reflexivity| left; unfold EXLEN, FLAGS, HCRC; cbn; lia
        | right; right; exact GZ| exact P6| reflexivity..| exact HISR].
    + reflexivity.
    + exact H0.
    + exact HLEN.
  - (* FEXTRA on: EXLEN's loop entry (       ) *)
    assert (F1 : Z.land (is_flags s) 1024 <> 0) by (rewrite H1; discriminate).
    rewrite H1. zs. try br_true.
    itr_groups MUf WMf.
    eapply (exlen_lp X (iset_mode s EXLEN) c (irset_bits (irset_hold r 0) 0) (mkSC _ _ _ _ _ _ _ _ _ _ _ _ _ _)).
    + eapply ILOOPg_intro; ired; [ireg .. |]. close_mem jf FRM STK ZS GA GT Gl Gw Gc Gwin ARRS LAY IN OUT MU WM.
    + cbn [sc12]. ireg.
    + cbn [sc26]. ireg.
    + exact XO0.
    + exact REGS0.
    + eapply PATGz_step; [exact HP| reflexivity| reflexivity| reflexivity| left; unfold EXLEN, FLAGS, HCRC; cbn; lia
        | right; right; exact GZ| exact P6| reflexivity..| exact HISR].
    + reflexivity.
    + exact F1.
    + cbn [ir_bits irset_bits irset_hold]. lia.
Qed.

(** past NEEDBITS 16, from        : state->head is NULL; with the header crc on, CRC2 of hold; then os_fin *)
Lemma os_tl : forall X s c r q ms,
  ILOOPg X (mkW s c r) PC_OS_T q ms -> sc26 q = wz (il_NI (ix_L X) + ir_next r) ->
  ix_ok X -> REGS c r -> PATGz X (mkW s c r) -> is_mode s = OS -> 0 <= is_length s < 2^32 ->
  evt psegs (fun ms' => IPOST X (arm_EXLEN (mkW (iset_mode (os_s1 s (ir_hold r)) EXLEN) c (irset_bits (irset_hold r 0) 0))) ms'
                        /\ LINV X (wof (arm_EXLEN (mkW (iset_mode (os_s1 s (ir_hold r)) EXLEN) c (irset_bits (irset_hold r 0) 0))))) ms.
Proof.
  intros X s c r [x5 x6 x7 x8 x12 x13 x14 x15 x16 x17 x26 x27 x28 x30] ms HL E26 XO HREGS HP HM HLEN.
  pose proof HP as (P1 & Pwb & Phd & P4 & P5 & P6 & P7 & P8 & Pwin & Pin & Pin1 & Pout & Pout1 & [PL PHD] & POB). cbn [w_s w_c w_r] in *.
  assert (GZ : GZF (is_flags s)) by (destruct P5 as [E|[E|E]]; [rewrite HM in E; discriminate E| rewrite HM in E; discriminate E| exact E]).
  pose proof GZ as (GZ1 & GZ2 & GZ3).
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  pose proof (REGS_hold64 c r HREGS) as RH64.
  assert (HAV : ir_have r < 2^31) by (rewrite Pin in Rnh; lia).
  assert (HISR : ISR s) by (split; assumption).
  assert (W4 : Z.land (is_wrap s) 4 = 4) by (destruct P1 as [E|E]; rewrite E; reflexivity).
  pose proof XO as XO0.
  destruct HL as (m & -> & HMEM). cbn [w_s w_c w_r sc5 sc6 sc7 sc8 sc12 sc13 sc14 sc15 sc16 sc17 sc26 sc27 sc28 sc30] in *. subst x26.
  pose proof HMEM as ((jf & FRM) & STK & [ZS ST] & IN & OUT & MI & MU & WM). unfold iframe_cells in FRM. cbn [w_r] in FRM.
  unfold iin in IN. unfold iout in OUT. unfold ix_W in MU.
  ix_open XO.
  pose proof (av8_zlength (ix_input X) (arr_len (ix_input X)) ltac:(lia)) as LIN.
  pose proof (iout_bytes_length (ix_rest0 X) c (ir_put r) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  open_IST ST. open_isA GA. open_izs ZS. cbn [w_s w_c w_r] in *. ifineS m.
  unfold PC_OS_T. zs. rewrite Phd. zs. try br_true.
  rd_sub GA 28%nat 1%nat 1%nat. zs. clear RD.
  zs. rewrite ?(land_ones64 (is_flags s)) by lia. rewrite ?(unsigned_lit (is_flags s)) by lia.
  rewrite (byte1_eq (is_flags s) 1 2 512) by (reflexivity || lia).
  unfold os_s1, hcrc_on. rewrite W4.
  destruct (Z.eqb_spec (Z.land (is_flags s) 512) 0) as [H0|H1]; cbn [negb andb Z.eqb].
  - (* no header crc: on to         *)
    zs. try br_true.
    eapply (os_fin X s c r (mkSC _ _ _ _ _ _ _ _ _ _ _ _ _ _));
      [eapply ILOOPg_intro; ired; [ireg .. | exact HMEM] | cbn [sc26]; ireg | exact XO0 | exact HREGS | exact HP | exact HM | exact HLEN].
  - (* the header crc (wrap & 4 is on): CRC2 of hold at sp + 116 (       ..       ) *)
    zs. try br_false.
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
    eapply (os_fin X (iset_check s (DeflateLz.crc32_upd (is_check s) [wrap8 (ir_hold r); wrap8 (Z.shiftr (ir_hold r) 8)])) c r
              (mkSC _ _ _ _ _ _ _ _ _ _ _ _ _ _)).
    + eapply ILOOPg_intro; ired; [ireg .. |].
      apply IMEM_intro; inorm;
        [ eexists; exact FRM | exact STK
        | eexists _, _, _, _, _; unfold izs_call_cells, izs_priv_cells, Z_ZCALLOC, Z_ZCFREE; cbn [app]; inorm; close_cells ZS
        | constructor; inorm; [unfold isA, isA_cells; inorm; close_cells GA| exact GT| exact Gl| exact Gw| exact Gc| exact Gwin| exact ARRS| exact LAY]
        | exact IN | unfold iout; exact OUT | eassumption | exact MU | exact WM ].
    + cbn [sc26]. ireg.
    + exact XO0.
    + exact HREGS.
    + eapply PATGz_step; [exact HP| reflexivity| reflexivity| reflexivity| left; cbn [is_mode iset_check]; rewrite HM; unfold OS, FLAGS, HCRC; lia
        | right; right; exact GZ| | reflexivity..| exact HISR].
      cbn [is_check iset_check].
      apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.FillWinModel.crc32_upd_range. intros
        b Hb. destruct Hb as [<-|[<-|[]]]; apply wrap8_range.
    + cbn [is_mode iset_check]. exact HM.
    + cbn [is_length iset_check]. exact HLEN.
Qed.

(** from the NEEDBITS 16 loop's entry         (the dispatch's, or TIME's fall-through), at PATGz *)
Lemma os_lp : forall X s c r q ms,
  ILOOPg X (mkW s c r) PC_OS_NB q ms -> sc26 q = wz (il_NI (ix_L X) + ir_next r) ->
  ix_ok X -> REGS c r -> PATGz X (mkW s c r) -> is_mode s = OS -> 0 <= is_length s < 2^32 -> ir_bits r < 16 ->
  evt psegs (fun ms' => IPOST X (arm_OS (mkW s c r)) ms' /\ LINV X (wof (arm_OS (mkW s c r)))) ms.
Proof.
  intros X s c r q ms HL E26 XO HREGS HP HM HLEN HB.
  pose proof HP as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Pin & Pin1 & _). cbn [w_s w_c w_r] in *.
  eapply evt_cut.
  { exact (os_nb16 X s c r q ms HL E26 XO HREGS Pin Pin1 HB). }
  intros ms1 [(r1 & q1 & EN & HJ & E26')|(r1 & EN & HLV)].
  2:{ rewrite (arm_OS_leave s c r _ EN). apply evt_done. split; [exact HLV|]. cbn [wof]. right; right.
      destruct (NBG_leave_facts c 16 s r r1 HREGS ltac:(lia) EN) as (_ & HPL & _).
      eapply PATGz_pulled; [exact HP| exact HPL| intros E; rewrite HM in E; discriminate E]. }
  rewrite (arm_OS_run s c r r1 EN).
  destruct (NEEDBITS_spec c 16 s r HREGS ltac:(lia)) as [(r' & EN' & HREGS1 & HPL & _)|(r' & EN' & _)]; [|rewrite EN in EN'; discriminate EN'].
  rewrite EN in EN'. injection EN' as <-.
  destruct HPL as (k & _ & _ & _ & _ & _ & _ & _ & EPUT & ELEFT & _ & EOUT & _).
  assert (HP1 : PATGz X (mkW s c r1))
    by (eapply PATGz_regs; [exact HP| assumption| assumption| assumption| intros E; rewrite HM in E; discriminate E]).
  exact (os_tl X s c r1 q1 ms1 HJ E26' XO HREGS1 HP1 HM HLEN).
Qed.

(** the OS arm from its dispatch entry, at PATGz *)
Lemma arm_OS_okz : forall flush, arm_stmtz flush OS PC_OS arm_OS.
Proof.
  intros flush X [s c r] x12 ms _ HL XO HW _ HP HM.
  pose proof HW as (HCORE & HREGS & _). cbn [w_s w_c w_r] in *.
  assert (HLEN : 0 <= is_length s < 2^32) by (destruct HCORE as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & H); exact H).
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  destruct HL as (x5 & x6 & x7 & x13 & x14 & x15 & x16 & x17 & x27 & x28 & x30 & m & -> & HMEM). cbn [w_s w_c w_r] in *.
  unfold PC_OS. zs. zs. br_cases KB; rewrite ?unsigned_lit in KB by lia.
  - (* bits <= 15: the loop's entry (       ) *)
    eapply (os_lp X s c r (mkSC x5 x6 x7 (wz (-3)) _ x13 x14 x15 x16 x17 (wz (il_NI (ix_L X) + ir_next r)) x27 x28 x30));
      [eapply ILOOPg_intro; ired; [ireg .. | exact HMEM] | reflexivity | exact XO | exact HREGS | exact HP | exact HM | exact HLEN | lia].
  - (* bits > 15: the tail (       ) *)
    zs.
    assert (EN : NEEDBITS 16 (mkW s c r) = ARun tt (mkW s c r)) by (rewrite NB_top; apply NB_done; lia).
    rewrite (arm_OS_run s c r r EN).
    eapply (os_tl X s c r (mkSC x5 x6 x7 (wz (-3)) _ x13 x14 x15 x16 x17 (wz (il_NI (ix_L X) + ir_next r)) x27 x28 x30));
      [eapply ILOOPg_intro; ired; [ireg .. | exact HMEM] | reflexivity | exact XO | exact HREGS | exact HP | exact HM | exact HLEN].
Qed.
