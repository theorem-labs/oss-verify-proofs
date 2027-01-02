(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* W5N (                  , N6: gzip and auto-detect). NEW. inflate's EXLEN arm on rt292, at PATGz:
   -        : FEXTRA off (flags & 0x400 = 0) goes to         (state->head is NULL; mode := EXTRA,        ) and on into
     EXTRA (       , Zn_infl_a_extra.ex_core); bits > 15 go to the tail (       ), else the NEEDBITS 16 loop (       );
   -        ..       : NEEDBITS 16 (a4 = bits, a5 = next; the leave is        );
   -        : length := hold (sw), state->head is NULL; with the header crc on, CRC2 of hold at sp + 116 (crc32_callK);
     INITBITS, mode := EXTRA (       ), into EXTRA.
   OS's tail falls into         /         (exlen_skip / exlen_lp). The model: Zn_gzh_model.arm_EXLEN_* . *)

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

(** sb of a register stores its low byte; sw its low word *)
Lemma le1_wz_any : forall z, le1 (wz z) = [Z_to_bv 8 z].
Proof.
  intros z. rewrite le1_byte. f_equal. apply bv_eq. rewrite !Z_to_bv_unsigned.
  unfold bv_wrap, bv_modulus. cbn [Z.of_N Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul].
  Z.div_mod_to_equations. lia.
Qed.

Lemma le4_wrap32 : forall z, le4 (wz z) = le4 (wz (wrap32 z)).
Proof.
  intros z. apply le4_wz_mod. rewrite Z_to_bv_unsigned, wrap32_mod.
  unfold bv_wrap, bv_modulus. cbn [Z.of_N Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul]. change (2^32) with 4294967296.
  Z.div_mod_to_equations. lia.
Qed.

Lemma byte_wrap8 : forall z, bv_unsigned (Z_to_bv 8 z) = wrap8 z.
Proof.
  intros z. rewrite Z_to_bv_unsigned. unfold wrap8, bv_wrap, bv_modulus. cbn [Z.of_N].
  change 255 with (Z.ones 8). rewrite Z.land_ones by lia. reflexivity.
Qed.

Lemma wrap32_range : forall z, 0 <= wrap32 z < 2^32.
Proof. intros z. rewrite wrap32_mod. apply Z.mod_pos_bound. lia. Qed.

(** stated over an abstract buffer, so no conversion runs crc32_model on a concrete list *)
Lemma icrc32_upd_eq : forall c buf, icrc32_upd c buf = DeflateLz.crc32_upd c buf.
Proof. reflexivity. Qed.

Lemma icrc32_range : forall c buf, (forall b, In b buf -> 0 <= b < 256) -> 0 <= icrc32_upd c buf < 2^32.
Proof. intros c buf H. exact
  (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.FillWinModel.crc32_upd_range c buf H). Qed.

Lemma wrap8_range : forall z, 0 <= wrap8 z < 256.
Proof.
  intros z. unfold wrap8. change 255 with (Z.ones 8). rewrite Z.land_ones by lia.
  pose proof (Z.mod_pos_bound z (2^8) ltac:(lia)). lia.
Qed.

Definition PC_EL_SK : Z := (symaddr (Symbols.Plain.s_inflate + 0xea8)%Z).
Definition PC_EL_NB : Z := (symaddr (Symbols.Plain.s_inflate + 0xeb8)%Z).
Definition PC_EL_L : Z := (symaddr (Symbols.Plain.s_inflate + 0xec0)%Z).
Definition PC_EL_T : Z := (symaddr (Symbols.Plain.s_inflate + 0xef0)%Z).

Lemma exlen_loop : forall f X s c r q v12 ms,
  ILOOPg X (mkW s c r) PC_EL_L q ms -> sc14 q = wz (ir_bits r) -> sc15 q = wz (il_NI (ix_L X) + ir_next r) ->
  sc26 q = wz (il_NI (ix_L X) + ir_next r) -> sc12 q = v12 ->
  ix_ok X -> REGS c r -> ic_input c = ix_input X -> arr_len (ix_input X) < 2^31 -> ir_bits r < 16 -> 16 <= ir_bits r + 8 * Z.of_nat f ->
  evt psegs (NBG X s c (NEEDBITS_k f 16 (mkW s c r)) PC_EL_T
               (fun r1 q1 => sc12 q1 = v12 /\ sc26 q1 = wz (il_NI (ix_L X) + ir_next r1))) ms.
Proof.
  induction f as [|f IH]; intros X s c r [x5 x6 x7 x8 x12 x13 x14 x15 x16 x17 x26 x27 x28 x30] v12 ms HL E14 E15 E26 E12 XO HREGS Pin Pin1 HB Hf.
  { exfalso. cbn [Z.of_nat] in Hf. lia. }
  destruct HL as (m & -> & HMEM). cbn [w_s w_c w_r sc5 sc6 sc7 sc8 sc12 sc13 sc14 sc15 sc16 sc17 sc26 sc27 sc28 sc30] in *. subst x14 x15 x26 v12.
  pose proof HMEM as ((jf & FRM) & _ & _ & IN & _ & MI & _). unfold iin in IN. unfold iframe_cells in FRM. cbn [w_r] in FRM.
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  pose proof (Rin (ir_next r)) as RBy. pose proof (REGS_hold64 c r HREGS) as RH64.
  assert (HAV : ir_have r < 2^31) by (rewrite Pin in Rnh; lia).
  unfold PC_EL_L. ix_open XO.
  zs. br_cases K.
  - (* have 0: the leave (       : s10 := a5) *)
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
      eapply IH; [ eapply ILOOPg_intro; ired; [ireg .. |] | cbn [sc14]; rewrite E6; ireg | cbn [sc15]; rewrite E1; ireg | cbn [sc26]; rewrite E1; ireg
                 | reflexivity | exact XO | exact HREGS1 | exact Pin | exact Pin1 | rewrite E6; lia | rewrite E6; rewrite Nat2Z.inj_succ in Hf; lia ].
      eapply IMEM_regs; [exact HMEM| symmetry; assumption..].
    + rewrite (NB_pull f 16 s c r) by lia. rewrite (NB_done f 16 s c (RefInflateArmLib.pullr c r)) by (rewrite E6; lia).
      apply evt_done. left. eexists (RefInflateArmLib.pullr c r), _. split; [reflexivity|]. split.
      * eapply ILOOPg_intro; ired; [ireg .. |]. eapply IMEM_regs; [exact HMEM| symmetry; assumption..].
      * cbn [sc12 sc26]. rewrite E1. split; [reflexivity| ireg].
Qed.

Lemma exlen_nb16 : forall X s c r q v12 ms,
  ILOOPg X (mkW s c r) PC_EL_NB q ms -> sc26 q = wz (il_NI (ix_L X) + ir_next r) -> sc12 q = v12 ->
  ix_ok X -> REGS c r -> ic_input c = ix_input X -> arr_len (ix_input X) < 2^31 -> ir_bits r < 16 ->
  evt psegs (NBG X s c (NEEDBITS 16 (mkW s c r)) PC_EL_T (fun r1 q1 => sc12 q1 = v12 /\ sc26 q1 = wz (il_NI (ix_L X) + ir_next r1))) ms.
Proof.
  intros X s c r [x5 x6 x7 x8 x12 x13 x14 x15 x16 x17 x26 x27 x28 x30] v12 ms HL E26 E12 XO HREGS Pin Pin1 HB.
  destruct HL as (m & -> & HMEM). cbn [w_s w_c w_r sc5 sc6 sc7 sc8 sc12 sc13 sc14 sc15 sc16 sc17 sc26 sc27 sc28 sc30] in *. subst x26 v12.
  pose proof HMEM as ((jf & FRM) & _). unfold iframe_cells in FRM. cbn [w_r] in FRM.
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  unfold PC_EL_NB. ix_open XO. rewrite NB_top.
  do 2 zs.
  eapply (exlen_loop 8%nat X s c r (mkSC x5 x6 x7 x8 x12 x13 (wz (ir_bits r)) (wz (il_NI (ix_L X) + ir_next r)) x16 x17 (wz (il_NI (ix_L X) + ir_next r)) x27 x28 x30));
    [ eapply ILOOPg_intro; ired; [ireg .. | exact HMEM] | reflexivity | reflexivity | reflexivity | reflexivity | exact XO
    | exact HREGS | exact Pin | exact Pin1 | lia | cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia ].
Qed.

Local Ltac close_mem jf FRM STK ZS GA GT Gl Gw Gc Gwin ARRS LAY IN OUT MU WM :=
  apply IMEM_intro; inorm;
  [ exists jf; exact FRM | exact STK
  | eexists _, _, _, _, _; unfold izs_call_cells, izs_priv_cells, Z_ZCALLOC, Z_ZCFREE; cbn [app]; inorm; close_cells ZS
  | constructor; inorm; [unfold isA, isA_cells; inorm; close_cells GA| exact GT| exact Gl| exact Gw| exact Gc| exact Gwin| exact ARRS| exact LAY]
  | exact IN | unfold iout; exact OUT | eassumption | exact MU | exact WM ].

(** FEXTRA off, from        : state->head is NULL, mode := EXTRA (       ), into EXTRA *)
Lemma exlen_skip : forall X s c r q ms,
  ILOOPg X (mkW s c r) PC_EL_SK q ms -> sc26 q = wz (il_NI (ix_L X) + ir_next r) ->
  ix_ok X -> REGS c r -> PATGz X (mkW s c r) -> is_mode s = EXLEN -> Z.land (is_flags s) 1024 = 0 -> 0 <= is_length s < 2^32 ->
  evt psegs (fun ms' => IPOST X (arm_EXLEN (mkW s c r)) ms' /\ LINV X (wof (arm_EXLEN (mkW s c r)))) ms.
Proof.
  intros X s c r [x5 x6 x7 x8 x12 x13 x14 x15 x16 x17 x26 x27 x28 x30] ms HL E26 XO HREGS HP HM F0 HLEN.
  pose proof HP as (P1 & Pwb & Phd & P4 & P5 & P6 & P7 & P8 & Pwin & Pin & Pin1 & Pout & Pout1 & [PL PHD] & POB). cbn [w_s w_c w_r] in *.
  assert (GZ : GZF (is_flags s)) by (destruct P5 as [E|[E|E]]; [rewrite HM in E; discriminate E| rewrite HM in E; discriminate E| exact E]).
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  assert (HISR : ISR s) by (split; assumption).
  rewrite (arm_EXLEN_skip_run s c r F0).
  pose proof XO as XO0.
  destruct HL as (m & -> & HMEM). cbn [w_s w_c w_r sc5 sc6 sc7 sc8 sc12 sc13 sc14 sc15 sc16 sc17 sc26 sc27 sc28 sc30] in *. subst x26.
  pose proof HMEM as ((jf & FRM) & STK & [ZS ST] & IN & OUT & MI & MU & WM). unfold iframe_cells in FRM. cbn [w_r] in FRM.
  unfold iin in IN. unfold iout in OUT. unfold ix_W in MU.
  ix_open XO.
  pose proof (av8_zlength (ix_input X) (arr_len (ix_input X)) ltac:(lia)) as LIN.
  pose proof (iout_bytes_length (ix_rest0 X) c (ir_put r) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  open_IST ST. open_isA GA. open_izs ZS. cbn [w_s w_c w_r] in *. ifineS m.
  unfold PC_EL_SK. zs. rewrite Phd. zs. try br_true.
  do 2 zs.
  itr_groups MUf WMf.
  eapply (ex_core X (iset_mode s EXTRA) c r (mkSC _ _ _ _ _ _ _ _ _ _ _ _ _ _)).
  - eapply ILOOPg_intro; ired; [ireg .. |]. close_mem jf FRM STK ZS GA GT Gl Gw Gc Gwin ARRS LAY IN OUT MU WM.
  - cbn [sc26]. ireg.
  - exact XO0.
  - exact HREGS.
  - eapply PATGz_step; [exact HP| reflexivity| reflexivity| reflexivity| left; unfold EXTRA, FLAGS, HCRC; cbn; lia
      | right; right; exact GZ| exact P6| reflexivity..| exact HISR].
  - reflexivity.
  - exact HLEN.
Qed.

(** past NEEDBITS 16, from        : length := hold; with the header crc on, CRC2 of hold; INITBITS, mode EXTRA, into EXTRA *)
Lemma exlen_tl : forall X s c r q ms,
  ILOOPg X (mkW s c r) PC_EL_T q ms -> sc12 q = wz (is_flags s) -> sc26 q = wz (il_NI (ix_L X) + ir_next r) ->
  ix_ok X -> REGS c r -> PATGz X (mkW s c r) -> is_mode s = EXLEN ->
  evt psegs (fun ms' => IPOST X (arm_EXTRA (mkW (iset_mode (el_s1 s (ir_hold r)) EXTRA) c (irset_bits (irset_hold r 0) 0))) ms'
                        /\ LINV X (wof (arm_EXTRA (mkW (iset_mode (el_s1 s (ir_hold r)) EXTRA) c (irset_bits (irset_hold r 0) 0))))) ms.
Proof.
  intros X s c r [x5 x6 x7 x8 x12 x13 x14 x15 x16 x17 x26 x27 x28 x30] ms HL E12 E26 XO HREGS HP HM.
  pose proof HP as (P1 & Pwb & Phd & P4 & P5 & P6 & P7 & P8 & Pwin & Pin & Pin1 & Pout & Pout1 & [PL PHD] & POB). cbn [w_s w_c w_r] in *.
  assert (GZ : GZF (is_flags s)) by (destruct P5 as [E|[E|E]]; [rewrite HM in E; discriminate E| rewrite HM in E; discriminate E| exact E]).
  pose proof GZ as (GZ1 & GZ2 & GZ3).
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  pose proof (REGS_hold64 c r HREGS) as RH64.
  assert (HAV : ir_have r < 2^31) by (rewrite Pin in Rnh; lia).
  assert (HISR : ISR s) by (split; assumption).
  assert (W4 : Z.land (is_wrap s) 4 = 4) by (destruct P1 as [E|E]; rewrite E; reflexivity).
  assert (REGS0 : REGS c (irset_bits (irset_hold r 0) 0)).
  { unfold REGS, HB. ired. change (2 ^ 0) with 1.
    split; [exact Rn|]. split; [exact Rh|]. split; [exact Rnh|]. split; [exact Rp|]. split; [exact Rl|]. split; [exact Rpl|].
    split; [lia|]. split; [exact Rin|]. split; [exact Rli| exact Rlo]. }
  assert (L512 : Z.land (is_flags s) 512 = 0 \/ Z.land (is_flags s) 512 = 512)
    by (rewrite (land_pow2' (is_flags s) 9 512) by (reflexivity || lia); destruct (Z.testbit (is_flags s) 9); auto).
  pose proof XO as XO0.
  destruct HL as (m & -> & HMEM). cbn [w_s w_c w_r sc5 sc6 sc7 sc8 sc12 sc13 sc14 sc15 sc16 sc17 sc26 sc27 sc28 sc30] in *. subst x12 x26.
  pose proof HMEM as ((jf & FRM) & STK & [ZS ST] & IN & OUT & MI & MU & WM). unfold iframe_cells in FRM. cbn [w_r] in FRM.
  unfold iin in IN. unfold iout in OUT. unfold ix_W in MU.
  ix_open XO.
  pose proof (av8_zlength (ix_input X) (arr_len (ix_input X)) ltac:(lia)) as LIN.
  pose proof (iout_bytes_length (ix_rest0 X) c (ir_put r) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  open_IST ST. open_isA GA. open_izs ZS. cbn [w_s w_c w_r] in *. ifineS m.
  unfold PC_EL_T. zs. rewrite Phd. zs. zs. try br_true.
  zs.
  unfold el_s1, hcrc_on. rewrite W4.
  destruct L512 as [H0|H1].
  - (* no header crc:        , INITBITS, mode EXTRA, into EXTRA *)
    rewrite H0. cbn [Z.eqb negb andb]. zs. try br_true.
    do 3 zs. do 2 zs.
    itr_groups MUf WMf.
    eapply (ex_core X (iset_mode (iset_length s (wrap32 (ir_hold r))) EXTRA) c (irset_bits (irset_hold r 0) 0) (mkSC _ _ _ _ _ _ _ _ _ _ _ _ _ _)).
    + eapply ILOOPg_intro; ired; [ireg .. |].
      apply IMEM_intro; inorm;
        [ exists jf; exact FRM | exact STK
        | eexists _, _, _, _, _; unfold izs_call_cells, izs_priv_cells, Z_ZCALLOC, Z_ZCFREE; cbn [app]; inorm; close_cells ZS
        | constructor; inorm; [unfold isA, isA_cells; inorm; close_cells GA; first [apply le4_wrap32| symmetry; apply le4_wrap32]| exact GT| exact Gl| exact Gw| exact Gc| exact Gwin| exact ARRS| exact LAY]
        | exact IN | unfold iout; exact OUT | eassumption | exact MU | exact WM ].
    + cbn [sc26]. ireg.
    + exact XO0.
    + exact REGS0.
    + eapply PATGz_step; [exact HP| reflexivity| reflexivity| reflexivity| left; unfold EXTRA, FLAGS, HCRC; cbn; lia
        | right; right; exact GZ| exact P6| reflexivity..| exact HISR].
    + reflexivity.
    + apply wrap32_range.
  - (* the header crc (wrap & 4 is on): CRC2 of hold at sp + 116 (       ..       ) *)
    rewrite H1. cbn [Z.eqb negb andb]. zs. try br_false.
    rd_sub GA 16%nat 0%nat 1%nat. zs. clear RD.
    zs. rewrite zx8_lit by lia. rewrite (Z.mod_small (is_wrap s) (2^8)) by lia. rewrite W4. zs. try br_true.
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
    (* the crc as the model's wrap8 list. The model's icrc32_upd is turned into the machine's DeflateLz.crc32_upd by
       a REWRITE (icrc32_upd_eq), never by conversion: at a concrete list the kernel unfolds crc32_model and its
       8-step xt towers grow exponentially (the Qed hung for 300 s) *)
    lazymatch goal with |- context [DeflateLz.crc32_upd ?k ?l] =>
      replace (DeflateLz.crc32_upd k l) with (DeflateLz.crc32_upd k [wrap8 (ir_hold r); wrap8 (Z.shiftr (ir_hold r) 8)])
        by (cbn [map]; rewrite !byte_wrap8; reflexivity) end.
    do 11 zs.
    frame_merge4 FRM.
    itr_groups MUf WMf.
    change (is_check (iset_length s (wrap32 (ir_hold r)))) with (is_check s).
    rewrite icrc32_upd_eq.
    eapply (ex_core X _ c (irset_bits (irset_hold r 0) 0) (mkSC _ _ _ _ _ _ _ _ _ _ _ _ _ _)).
    + eapply ILOOPg_intro; ired; [ireg .. |].
      apply IMEM_intro; inorm;
        [ eexists; exact FRM | exact STK
        | eexists _, _, _, _, _; unfold izs_call_cells, izs_priv_cells, Z_ZCALLOC, Z_ZCFREE; cbn [app]; inorm; close_cells ZS
        | constructor; inorm; [unfold isA, isA_cells; inorm; close_cells GA; first [apply le4_wrap32| symmetry; apply le4_wrap32]
                              | exact GT| exact Gl| exact Gw| exact Gc| exact Gwin| exact ARRS| exact LAY]
        | exact IN | unfold iout; exact OUT | eassumption | exact MU | exact WM ].
    + cbn [sc26]. ireg.
    + exact XO0.
    + exact REGS0.
    + eapply PATGz_step; [exact HP| reflexivity| reflexivity| reflexivity| left; unfold EXTRA, FLAGS, HCRC; cbn; lia
        | right; right; exact GZ| | reflexivity..| exact HISR].
      cbn [is_check iset_mode iset_check iset_length].
      apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.FillWinModel.crc32_upd_range. intros
        b Hb. destruct Hb as [<-|[<-|[]]]; apply wrap8_range.
    + reflexivity.
    + cbn [is_length iset_mode iset_check iset_length]. exact (wrap32_range (ir_hold r)).
Qed.

(** FEXTRA on, from the NEEDBITS 16 loop's entry         (the dispatch's, or OS's fall-through), at PATGz *)
Lemma exlen_lp : forall X s c r q ms,
  ILOOPg X (mkW s c r) PC_EL_NB q ms -> sc12 q = wz (is_flags s) -> sc26 q = wz (il_NI (ix_L X) + ir_next r) ->
  ix_ok X -> REGS c r -> PATGz X (mkW s c r) -> is_mode s = EXLEN -> Z.land (is_flags s) 1024 <> 0 -> ir_bits r < 16 ->
  evt psegs (fun ms' => IPOST X (arm_EXLEN (mkW s c r)) ms' /\ LINV X (wof (arm_EXLEN (mkW s c r)))) ms.
Proof.
  intros X s c r q ms HL E12 E26 XO HREGS HP HM F1 HB.
  pose proof HP as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Pin & Pin1 & _). cbn [w_s w_c w_r] in *.
  eapply evt_cut.
  { exact (exlen_nb16 X s c r q (wz (is_flags s)) ms HL E26 E12 XO HREGS Pin Pin1 HB). }
  intros ms1 [(r1 & q1 & EN & HJ & E12' & E26')|(r1 & EN & HLV)].
  2:{ rewrite (arm_EXLEN_leave s c r _ F1 EN). apply evt_done. split; [exact HLV|]. cbn [wof]. right; right.
      destruct (NBG_leave_facts c 16 s r r1 HREGS ltac:(lia) EN) as (_ & HPL & _).
      eapply PATGz_pulled; [exact HP| exact HPL| intros E; rewrite HM in E; discriminate E]. }
  rewrite (arm_EXLEN_run s c r r1 F1 EN).
  destruct (NEEDBITS_spec c 16 s r HREGS ltac:(lia)) as [(r' & EN' & HREGS1 & HPL & _)|(r' & EN' & _)]; [|rewrite EN in EN'; discriminate EN'].
  rewrite EN in EN'. injection EN' as <-.
  destruct HPL as (k & _ & _ & _ & _ & _ & _ & _ & EPUT & ELEFT & _ & EOUT & _).
  assert (HP1 : PATGz X (mkW s c r1))
    by (eapply PATGz_regs; [exact HP| assumption| assumption| assumption| intros E; rewrite HM in E; discriminate E]).
  exact (exlen_tl X s c r1 q1 ms1 HJ E12' E26' XO HREGS1 HP1 HM).
Qed.

(** the EXLEN arm from its dispatch entry, at PATGz *)
Lemma arm_EXLEN_okz : forall flush, arm_stmtz flush EXLEN PC_EXLEN arm_EXLEN.
Proof.
  intros flush X [s c r] x12 ms _ HL XO HW _ HP HM.
  pose proof HW as (HCORE & HREGS & _). cbn [w_s w_c w_r] in *.
  assert (HLEN : 0 <= is_length s < 2^32) by (destruct HCORE as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & H); exact H).
  pose proof HP as (P1 & Pwb & Phd & P4 & P5 & P6 & P7 & P8 & Pwin & Pin & Pin1 & Pout & Pout1 & [PL PHD] & POB). cbn [w_s w_c w_r] in *.
  assert (GZ : GZF (is_flags s)) by (destruct P5 as [E|[E|E]]; [rewrite HM in E; discriminate E| rewrite HM in E; discriminate E| exact E]).
  pose proof GZ as (GZ1 & GZ2 & GZ3).
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  assert (L1024 : Z.land (is_flags s) 1024 = 0 \/ Z.land (is_flags s) 1024 = 1024)
    by (rewrite (land_pow2' (is_flags s) 10 1024) by (reflexivity || lia); destruct (Z.testbit (is_flags s) 10); auto).
  destruct HL as (x5 & x6 & x7 & x13 & x14 & x15 & x16 & x17 & x27 & x28 & x30 & m & -> & HMEM). cbn [w_s w_c w_r] in *.
  pose proof HMEM as (_ & _ & [_ ST] & _). open_IST ST. open_isA GA. cbn [w_s] in GA.
  unfold PC_EXLEN. zs. zs. rewrite ?zx32_lit by lia. rewrite ?(Z.mod_small (is_flags s) (2^32)) by lia.
  destruct L1024 as [H0|H1].
  - (* FEXTRA off:         *)
    rewrite H0. zs. try br_true.
    eapply (exlen_skip X s c r (mkSC x5 x6 x7 (wz (-3)) _ _ x14 x15 x16 x17 (wz (il_NI (ix_L X) + ir_next r)) x27 x28 x30));
      [eapply ILOOPg_intro; ired; [ireg .. | exact HMEM] | reflexivity | exact XO | exact HREGS | exact HP | exact HM | exact H0 | exact HLEN].
  - assert (F1 : Z.land (is_flags s) 1024 <> 0) by (rewrite H1; discriminate).
    rewrite H1. zs. try br_false.
    zs. zs. br_cases KB; rewrite ?unsigned_lit in KB by lia.
    + (* bits > 15: the tail (       ) *)
      assert (EN : NEEDBITS 16 (mkW s c r) = ARun tt (mkW s c r)) by (rewrite NB_top; apply NB_done; lia).
      rewrite (arm_EXLEN_run s c r r F1 EN).
      eapply (exlen_tl X s c r (mkSC x5 x6 x7 (wz (-3)) _ _ x14 x15 x16 x17 (wz (il_NI (ix_L X) + ir_next r)) x27 x28 x30));
        [eapply ILOOPg_intro; ired; [ireg .. | exact HMEM] | reflexivity | reflexivity | exact XO | exact HREGS | exact HP | exact HM].
    + (* bits <= 15: the loop's entry (       ) *)
      zs.
      eapply (exlen_lp X s c r (mkSC x5 x6 x7 (wz (-3)) _ _ x14 x15 x16 x17 (wz (il_NI (ix_L X) + ir_next r)) x27 x28 x30));
        [eapply ILOOPg_intro; ired; [ireg .. | exact HMEM] | reflexivity | reflexivity | exact XO | exact HREGS | exact HP | exact HM | exact F1 | lia].
Qed.
