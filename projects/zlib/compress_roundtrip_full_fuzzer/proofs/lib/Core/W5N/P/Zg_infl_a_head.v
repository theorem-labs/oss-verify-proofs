(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* W5N (                  , N4: inflate at every window 8..15 and the header window 0): copy of                        md5                                 ; module paths of the copied set moved to W5N (                  ). N4's window edits are marked [N4]. *)
(* W5R at 1.4 (                       ,                         after unit-d's               ): copy of                        md5                                 ; module paths of W5P's Z_drep / Z_irep dependents moved to W5R; Z_ZCALLOC / Z_ZCFREE are the harness's 1.4 rt_zalloc         / rt_zfree        . *)
(* w5-carry r2 (unit-d): P/Zg_infl_a_head.v, source md5                                 , mover md5                                  *)
(* reloc-w5rt e76c19fb876c32278c2f2a922dfc57cb *)
(* W5N at 1.4 (pc-inflate           , round B inflate class,                      ): diff3 merge of live W5N (       's N4 edits) with             's 1.4 W5R port over their common W5R base. *)
(* [comment removed for export] *)
(* reloc_lits: moved to the unpatched link *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Image
  ubsan_halts.Lib.ZBridge ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5N.P.Z_ikit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5N.P.Z_infl_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5N.P.Z_infl_defs2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5N.P.Zg_infl_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.P.Z_infl_pure.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.P.Z_infl_pure2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Z_infl_pure3.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.P.Z_adler32.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.P.Zh_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.AdlerModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.InflateArms.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.Inflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefInflateSafeD.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefInflateSafeTY.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefInflateArmLib.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.Z.RefInflateA_HDR.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.Z.RefInflateA_HEAD.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.DeflateLz.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefInflateSafeH.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZL2W.RtImage.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5N.P.Zn_crc_kit.
  
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5N.P.Zn_gz_kit.   (* [N6] CRC2 bytes,
  the frame merge *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZL2C.Crc32Null
  ubsan_halts.ZL2C.Crc32Iface.   (* [N6] crc32_null_spec, crc32_postS *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.WalkStore.
Local Notation psegs := RtImage.rt_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
(* [N6] ZL2C's crc32 walk (GzW/S1) sets this flag false globally; the proofs here were built with it true *)
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).

Definition PC_HEAD_NB : Z := (symaddr (Symbols.Plain.s_inflate + 0x1a0)%Z).
Definition PC_HEAD_J : Z := (symaddr (Symbols.Plain.s_inflate + 0xb3c)%Z).

Definition PC_HEAD_L : Z := (symaddr (Symbols.Plain.s_inflate + 0x1ac)%Z).

Lemma head_loop : forall f X s c r q v12 ms,
  ILOOPg X (mkW s c r) PC_HEAD_L q ms -> sc13 q = wz (ir_bits r) -> sc26 q = wz (il_NI (ix_L X) + ir_next r) -> sc12 q = v12 ->
  ix_ok X -> REGS c r -> ic_input c = ix_input X -> arr_len (ix_input X) < 2^31 -> ir_bits r < 16 -> 16 <= ir_bits r + 8 * Z.of_nat f ->
  evt psegs (NBG X s c (NEEDBITS_k f 16 (mkW s c r)) PC_HEAD_J
               (fun r1 q1 => sc12 q1 = v12 /\ sc26 q1 = wz (il_NI (ix_L X) + ir_next r1) /\ sc27 q1 = wz (il_NI (ix_L X) + ir_next r1))) ms.
Proof.
  induction f as [|f IH]; intros X s c r [x5 x6 x7 x8 x12 x13 x14 x15 x16 x17 x26 x27 x28 x30] v12 ms HL E13 E26 E12 XO HREGS Pin Pin1 HB Hf.
  { exfalso. cbn [Z.of_nat] in Hf. lia. }
  destruct HL as (m & -> & HMEM). cbn [w_s w_c w_r sc5 sc6 sc7 sc8 sc12 sc13 sc14 sc15 sc16 sc17 sc26 sc27 sc28 sc30] in *. subst x13 x26 v12.
  pose proof HMEM as ((jf & FRM) & _ & _ & IN & _ & MI & _). unfold iin in IN. unfold iframe_cells in FRM. cbn [w_r] in FRM.
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  pose proof (Rin (ir_next r)) as RBy. pose proof (REGS_hold64 c r HREGS) as RH64.
  assert (HAV : ir_have r < 2^31) by (rewrite Pin in Rnh; lia).
  unfold PC_HEAD_L. ix_open XO.
  zs. br_cases K.
  -
    assert (NXT : 0 <= ir_next r < arr_len (ix_input X)) by (rewrite <- Pin; lia).
    destruct (pull_step c r r HREGS (proj1 RB) (pulled_refl r Rh (conj RB RH)) ltac:(lia) ltac:(lia)) as (HREGS1 & HPL1 & E1 & E2 & E5 & E6 & E3 & E4 & E7 & E8 & E9 & RH1).
    do 2 zs.
    pose proof (u8ro_read psegs _ _ _ (ir_next r) _ (wa (il_NI (ix_L X) + ir_next r)) IN (av8_nth _ _ _ NXT) ltac:(lia) eq_refl) as RD.
    zs. clear RD. do 8 zs. rewrite <- Pin. rewrite !pull_shift by lia. br_cases K3.
    +
      rewrite (NB_pull f 16 s c r) by lia.
      eapply IH; [ eapply ILOOPg_intro; ired; [ireg .. |] | cbn [sc13]; rewrite E6; ireg | cbn [sc26]; rewrite E1; ireg | reflexivity
                 | exact XO | exact HREGS1 | exact Pin | exact Pin1 | rewrite E6; lia | rewrite E6; rewrite Nat2Z.inj_succ in Hf; lia ].
      eapply IMEM_regs; [exact HMEM| symmetry; assumption..].
    +
      rewrite (NB_pull f 16 s c r) by lia. rewrite (NB_done f 16 s c (RefInflateArmLib.pullr c r)) by (rewrite E6; lia).
      zs. apply evt_done. left. eexists (RefInflateArmLib.pullr c r), _. split; [reflexivity|]. split.
      * eapply ILOOPg_intro; ired; [ireg .. |]. eapply IMEM_regs; [exact HMEM| symmetry; assumption..].
      * cbn [sc12 sc26 sc27]. rewrite E1. split; [reflexivity| split; ireg].
  -
    rewrite (NB_dry f 16 s c r) by lia.
    do 2 zs.
    apply evt_done. right. exists r. split; [reflexivity|].
    eapply ILEAVE_intro; ired; [ireg .. |]. eapply IMEML_of_IMEM; [exact HMEM| reflexivity..].
Qed.

Lemma head_nb16 : forall X s c r q v12 ms,
  ILOOPg X (mkW s c r) PC_HEAD_NB q ms -> sc26 q = wz (il_NI (ix_L X) + ir_next r) -> sc12 q = v12 ->
  ix_ok X -> REGS c r -> PATG X (mkW s c r) ->
  evt psegs (NBG X s c (NEEDBITS 16 (mkW s c r)) PC_HEAD_J (fun r1 q1 => sc12 q1 = v12
               /\ sc26 q1 = wz (il_NI (ix_L X) + ir_next r1) /\ sc27 q1 = wz (il_NI (ix_L X) + ir_next r1))) ms.
Proof.
  intros X s c r [x5 x6 x7 x8 x12 x13 x14 x15 x16 x17 x26 x27 x28 x30] v12 ms HL E26 E12 XO HREGS HP.
  destruct HL as (m & -> & HMEM). cbn [w_s w_c w_r sc5 sc6 sc7 sc8 sc12 sc13 sc14 sc15 sc16 sc17 sc26 sc27 sc28 sc30] in *. subst x26 v12.
  pose proof HMEM as ((jf & FRM) & _). unfold iframe_cells in FRM. cbn [w_r] in FRM.
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  pose proof HP as (_ & _ & _ & _ & _ & _ & Pin & Pin1 & _). cbn [w_s w_c w_r] in *.
  unfold PC_HEAD_NB. ix_open XO. rewrite NB_top.
  do 2 zs. br_cases K.
  -
    rewrite (NB_done 8 16 s c r) by lia.
    zs. apply evt_done. left. eexists r, _. split; [reflexivity|]. split.
    + eapply ILOOPg_intro; ired; [ireg .. |]. exact HMEM.
    + cbn [sc12 sc26 sc27]. repeat split; reflexivity.
  - zs.
    eapply (head_loop 8%nat X s c r (mkSC x5 x6 x7 x8 x12 (wz (ir_bits r)) x14 x15 x16 x17 (wz (il_NI (ix_L X) + ir_next r)) x27 x28 x30));
      [ eapply ILOOPg_intro; ired; [ireg .. | exact HMEM] | reflexivity | reflexivity | reflexivity | exact XO
      | exact HREGS | exact Pin | exact Pin1 | lia | cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia ].
Qed.

Local Ltac close_mem jf FRM STK ZS GA GT Gl Gw Gc Gwin ARRS LAY IN OUT MU WM :=
  apply IMEM_intro; inorm;
  [ exists jf; exact FRM | exact STK
  | eexists _, _, _, _, _; unfold izs_call_cells, izs_priv_cells, Z_ZCALLOC, Z_ZCFREE; cbn [app]; inorm; close_cells ZS
  | constructor; inorm; [unfold isA, isA_cells; inorm; close_cells GA| exact GT| exact Gl| exact Gw| exact Gc| exact Gwin| exact ARRS| exact LAY]
  | exact IN | unfold iout; exact OUT | eassumption | exact MU | exact WM ].

(* [N6] like close_mem, the frame's junk cell given by unification (CRC2 / CRC4 rewrote two or four of its bytes) *)
Local Ltac close_memE FRM STK ZS GA GT Gl Gw Gc Gwin ARRS LAY IN OUT MU WM :=
  apply IMEM_intro; inorm;
  [ eexists; exact FRM | exact STK
  | eexists _, _, _, _, _; unfold izs_call_cells, izs_priv_cells, Z_ZCALLOC, Z_ZCFREE; cbn [app]; inorm; close_cells ZS
  | constructor; inorm; [unfold isA, isA_cells; inorm; close_cells GA| exact GT| exact Gl| exact Gw| exact Gc| exact Gwin| exact ARRS| exact LAY]
  | exact IN | unfold iout; exact OUT | eassumption | exact MU | exact WM ].

Definition PC_HEAD_Z : Z := (symaddr (Symbols.Plain.s_inflate + 0xc10)%Z).
Definition PC_HEAD_G : Z := (symaddr (Symbols.Plain.s_inflate + 0xb50)%Z).

(** [N6] the zlib header from rt292         (state->head is NULL), every wrap 5..7: wrap 6 allows no zlib header
    (inflate.c `!(state->wrap & 1)`), BAD incorrect header check (       ); wrap 5 / 7 the 1.3.1 walk *)
Lemma head_zpath : forall X s c r q ms,
  ILOOPg X (mkW s c r) PC_HEAD_Z q ms -> sc12 q = wz (is_wrap s) -> sc26 q = wz (il_NI (ix_L X) + ir_next r) -> sc27 q = wz (il_NI (ix_L X) + ir_next r) ->
  ix_ok X -> REGS c r -> PATG X (mkW s c r) -> is_mode s = HEAD -> 16 <= ir_bits r -> ir_put r = 0 ->
  is_wrap s <> 0 ->   (* [N7] raw goes to TYPEDO before the header (head_raw) *)
  evt psegs (fun ms' => IPOST X (hd_zres s c r) ms' /\ PATG X (wof (hd_zres s c r))) ms.
Proof.
  intros X s c r [x5 x6 x7 x8 x12 x13 x14 x15 x16 x17 x26 x27 x28 x30] ms HL E12 E26 E27 XO HREGS HP HM HB16 HPUT0 HW0.
  pose proof HP as (Pw & Pwb & Phd & Pfl & Pgz & Pwin & Pin & Pin1 & Pout & Pout1 & [PL PHD] & POB). cbn [w_s w_c w_r] in *.
  destruct Pw as [Pw0|Pw]; [exfalso; exact (HW0 Pw0)|].   (* [N7] *)
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  assert (RH64 : 0 <= ir_hold r < 2^64).
  { split; [lia|]. eapply Z.lt_le_trans; [exact (proj2 RH)|]. apply Z.pow_le_mono_r; lia. }
  assert (HISR : ISR s) by (split; assumption).
  assert (WR : 5 <= is_wrap s <= 7) by (destruct Pw as [E|[E|E]]; lia).
  assert (WLm : Z.land (is_wrap s) 18446744073709551615 = is_wrap s).
  { change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia. apply Z.mod_small. lia. }
  unfold hd_zres. cbv zeta.
  rewrite (hd_x_spec (ir_hold r) RH64).
  clear RH Rin Pfl PL PHD HREGS.
  iarm_openg HL. subst x12 x26 x27. ix_open XO.
  pose proof (av8_zlength (ix_input X) (arr_len (ix_input X)) ltac:(lia)) as LIN.
  pose proof (iout_bytes_length (ix_rest0 X) c (ir_put r) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  open_IST ST. open_isA GA. open_izs ZS. ifineS m.
  unfold PC_HEAD_Z. zs. rewrite Phd. zs. br_true. zs. rewrite ?WLm.
  destruct (Z.eqb_spec (Z.land (is_wrap s) 1) 0) as [W1|W1].
  { (* wrap 6 *)
    rewrite W1. zs. br_true. change (0 =? 0) with true. cbn [orb].
    do 8 zs.
    itr_groups MUf WMf.
    apply evt_done. split.
    + cbn [IPOST]. eexists. eapply ILOOP_intro; ired; [ireg .. |].
      close_mem jf FRM STK ZS GA GT Gl Gw Gc Gwin ARRS LAY IN OUT MU WM.
    + cbn [wof]. eapply PATG_step_bad; [exact HP| exact HM| reflexivity ..| exact HISR]. }
  assert (W1' : Z.land (is_wrap s) 1 = 1).
  { destruct Pw as [E|[E|E]]; rewrite E in W1 |- *; [reflexivity| exfalso; apply W1; reflexivity| reflexivity]. }
  rewrite W1'. zs. br_false. change (1 =? 0) with false. cbn [orb].
  do 12 zs. br_cases K; rewrite hd_x_clang in K by lia; change 18446744073709551615 with (Z.ones 64) in K; rewrite Z.land_ones in K by lia.
  2:{
      assert (E31 : (hd_x (ir_hold r) mod 31 =? 0) = false) by (apply Z.eqb_neq; intros E0; apply (proj2 (mod31_clang _ (hd_x_range _ RH64))) in E0; lia).
      rewrite E31. cbn [negb].
      do 8 zs.
      itr_groups MUf WMf.
      apply evt_done. split.
      + cbn [IPOST]. eexists. eapply ILOOP_intro; ired; [ireg .. |].
        close_mem jf FRM STK ZS GA GT Gl Gw Gc Gwin ARRS LAY IN OUT MU WM.
      + cbn [wof]. eapply PATG_step_bad; [exact HP| exact HM| reflexivity ..| exact HISR]. }
  assert (E31 : (hd_x (ir_hold r) mod 31 =? 0) = true) by (apply Z.eqb_eq; apply (proj1 (mod31_clang _ (hd_x_range _ RH64))); exact K).
  rewrite E31. cbn [negb]. clear K E31.
  assert (EB4 : forall h, 0 <= h -> BITSv h 4 = Z.land h 15) by (intros h Hh; rewrite BITSv_mod by lia; change 15 with (Z.ones 4); rewrite Z.land_ones by lia; reflexivity).
  rewrite (EB4 _ (proj1 RH64)). unfold Z_DEFLATED.
  do 4 zs. br_cases K.
  -
    replace (Z.land (ir_hold r) 15 =? 8) with false by (symmetry; apply Z.eqb_neq; exact K). cbn [negb].
    do 14 zs.
    itr_groups MUf WMf.
    apply evt_done. split.
    + cbn [IPOST]. eexists. eapply ILOOP_intro; ired; [ireg .. |].
      close_mem jf FRM STK ZS GA GT Gl Gw Gc Gwin ARRS LAY IN OUT MU WM.
    + cbn [wof]. eapply PATG_step_bad; [exact HP| exact HM| reflexivity ..| exact HISR].
  - replace (Z.land (ir_hold r) 15 =? 8) with true by (symmetry; apply Z.eqb_eq; exact K). cbn [negb].
    rewrite Pwb. do 4 zs.
    assert (RL4 : 0 <= Z.land (Z.shiftr (ir_hold r) 4) (Z.ones 4) <= 15).
    { rewrite Z.land_ones by lia. pose proof (Z.mod_pos_bound (Z.shiftr (ir_hold r) 4) (2 ^ 4) ltac:(lia)) as Q. change (2 ^ 4) with 16 in Q. lia. }
    change (Z.ones 4) with 15 in RL4.
    assert (RS4 : 0 <= Z.shiftr (ir_hold r) 4) by (apply Z.shiftr_nonneg; lia).
    change (ir_hold (drop4 r)) with (Z.shiftr (ir_hold r) 4). rewrite (EB4 _ RS4).
    set (l4 := Z.land (Z.shiftr (ir_hold r) 4) 15) in *.
    br_cases K2.
    +
      replace (15 <? l4 + 8) with true by (symmetry; apply Z.ltb_lt; lia). cbn [orb].
      do 16 zs.
      itr_groups MUf WMf.
      apply evt_done. split.
      * cbn [IPOST]. eexists. unfold drop4. eapply ILOOP_intro; ired; [ireg .. |].
        close_mem jf FRM STK ZS GA GT Gl Gw Gc Gwin ARRS LAY IN OUT MU WM.
      * cbn [wof]. eapply PATG_step_bad; [exact HP| exact HM| reflexivity ..| exact HISR].
    + replace (15 <? l4 + 8) with false by (symmetry; apply Z.ltb_ge; lia). cbn [orb].
      zs. rewrite ?Pwb. do 2 zs. br_false. zs. br_cases KW.
      (* [N4] at 1.4 (pc-inflate merge; rt14        ..       ): wbits is not 0 (8..15), so the beqz is not taken;
         then bgeu wbits, len: taken (the first case) is the OK path to        , not taken falls into the BAD block at
                , invalid window size (the same 15 instructions as the len > 15 BAD) *)
      2:{
        match goal with |- context [?w <? l4 + 8] => replace (w <? l4 + 8) with true by (symmetry; apply Z.ltb_lt; lia) end.
        do 16 zs.
        itr_groups MUf WMf.
        apply evt_done. split.
        - cbn [IPOST]. eexists. unfold drop4. eapply ILOOP_intro; ired; [ireg .. |].
          close_mem jf FRM STK ZS GA GT Gl Gw Gc Gwin ARRS LAY IN OUT MU WM.
        - cbn [wof]. eapply PATG_step_bad; [exact HP| exact HM| reflexivity ..| exact HISR]. }
      match goal with |- context [?w <? l4 + 8] => replace (w <? l4 + 8) with false by (symmetry; apply Z.ltb_ge; lia) end.
      cbn [orb].   (* [N4] *)
      zs. br_true.
      do 8 zs.
      call (adler32_null_spec).
      1:{ lia. } 1:{ lia. } 1:{ lia. } 1:{ eassumption. }
      do 5 zs. zs. br_cases K3.
      *
        replace (Z.land (Z.shiftr (ir_hold r) 4) 512 =? 0) with true by (symmetry; apply Z.eqb_eq; apply (fdict_clang _ RH64); exact K3). cbn [negb].
        do 14 zs.
        itr_groups MUf WMf. rewrite dmax_clang in GA by lia.
        apply evt_done. split.
        -- cbn [IPOST]. eexists. unfold hd_ok_s, r00, iadler32_init. eapply ILOOP_intro; ired; [ireg .. |].
           close_mem jf FRM STK ZS GA GT Gl Gw Gc Gwin ARRS LAY IN OUT MU WM.
        -- cbn [wof]. unfold hd_ok_s, r00. eapply PATG_step; [exact HP| reflexivity| reflexivity| reflexivity| left; left; reflexivity| unfold TYPE, FLAGS, HCRC; cbn; lia| reflexivity..|]. exact HISR.   (* [N7] FLW *)
      *
        replace (Z.land (Z.shiftr (ir_hold r) 4) 512 =? 0) with false by (symmetry; apply Z.eqb_neq; intros E0; apply (fdict_clang _ RH64) in E0; lia). cbn [negb].
        do 15 zs.
        itr_groups MUf WMf. rewrite dmax_clang in GA by lia.
        apply evt_done. split.
        -- cbn [IPOST]. eexists. unfold hd_ok_s, r00, iadler32_init. eapply ILOOP_intro; ired; [ireg .. |].
           close_mem jf FRM STK ZS GA GT Gl Gw Gc Gwin ARRS LAY IN OUT MU WM.
        -- cbn [wof]. unfold hd_ok_s, r00. eapply PATG_step; [exact HP| reflexivity| reflexivity| reflexivity| left; left; reflexivity| unfold DICTID, FLAGS, HCRC; cbn; lia| reflexivity..| |exact HISR].   (* [N7] FLW *)
           ired. rewrite HPUT0. reflexivity.
Qed.

(** [N6] HEAD's gzip branch (rt292        ..       , then         to the dispatch): the window bits are kept (not 0),
    check := crc32(0, Z_NULL, 0) = 0 (            's Crc32Null), CRC2 of the magic at sp + 116 (crc32_callK, the
    buffer at or above crc32's caller's sp), INITBITS, mode := FLAGS. The check is the crc32 of 1f 8b, 4142483145. *)
Lemma head_gz : forall X s c r q ms,
  ILOOPg X (mkW s c r) PC_HEAD_G q ms -> sc26 q = wz (il_NI (ix_L X) + ir_next r) -> sc27 q = wz (il_NI (ix_L X) + ir_next r) ->
  ix_ok X -> REGS c r -> PATG X (mkW s c r) -> is_mode s = HEAD -> (is_wrap s = 6 \/ is_wrap s = 7) -> ir_hold r = 35615 ->
  16 <= ir_bits r -> ir_put r = 0 ->
  evt psegs (fun ms' => IPOST X (ARun tt (mkW (iset_mode (hd_gz_s s (ir_hold r)) FLAGS) c (r00 r))) ms'
                        /\ PATGz X (mkW (iset_mode (hd_gz_s s (ir_hold r)) FLAGS) c (r00 r))) ms.
Proof.
  intros X s c r [x5 x6 x7 x8 x12 x13 x14 x15 x16 x17 x26 x27 x28 x30] ms HL E26 E27 XO HREGS HP HM HW67 HH HB16 HPUT0.
  pose proof HP as (Pw & Pwb & Phd & Pfl & Pgz & Pwin & Pin & Pin1 & Pout & Pout1 & [PL PHD] & (POB & POW & POL & PNP & PHW)). cbn [w_s w_c w_r] in *.
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  assert (HISR : ISR s) by (split; assumption).
  assert (ECK : icrc32_upd icrc32_init [wrap8 (ir_hold r); wrap8 (Z.shiftr (ir_hold r) 8)] = 4142483145) by (rewrite HH; vm_compute; reflexivity).
  clear RH Rin Pfl PL PHD HREGS.
  iarm_openg HL. subst x26 x27. ix_open XO.
  pose proof (av8_zlength (ix_input X) (arr_len (ix_input X)) ltac:(lia)) as LIN.
  pose proof (iout_bytes_length (ix_rest0 X) c (ir_put r) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  open_IST ST. open_isA GA. open_izs ZS. ifineS m.
  unfold PC_HEAD_G. do 3 zs. br_true.
  do 3 zs. zs.
  call (crc32_null_spec). 1:{ eassumption. }
  zs. zs. zs.
  zs. change (le1 (wz 31)) with (le1 (zxb (Z_to_bv 8 31))). mem_after_store.   (* sb a1,116(sp): zs leaves le1 of a word *)
  zs. change (le1 (wz 139)) with (le1 (zxb (Z_to_bv 8 139))). mem_after_store.
  zs. zs. zs.
  assert (E224 : bv_unsigned (wz (bv_unsigned (ix_sp X) + -224)) = bv_unsigned (ix_sp X) + -224) by (apply unsigned_lit; lia). rewrite ?E224.
  rd_sub FRM 116%nat 0%nat 1%nat. rename RD into RD0. rd_sub FRM 117%nat 0%nat 1%nat. rename RD into RD1.
  pose proof (bytes_at_rd2 _ (bv_unsigned (ix_sp X) + -224) 116 _ _ ltac:(lia) ltac:(lia) RD0 RD1) as BY. rewrite ?E224.
  replace (bv_unsigned (ix_sp X) + -224 + 116) with (bv_unsigned (ix_sp X) + -108) in BY by lia.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    eapply evt_cut;
    [ eapply crc32_callK with (d := [Z_to_bv 8 31; Z_to_bv 8 139]); [lia| lia| cbn [length Z.of_nat Pos.of_succ_nat Pos.succ]; lia| cbn [length Z.of_nat Pos.of_succ_nat Pos.succ]; lia| exact BY
                          | eassumption| rewrite E224; exact STK| rewrite E224; lia| rewrite E224; lia
                          | right; rewrite E224; lia| reflexivity| reflexivity]
    | cbv beta; unfold crc32_postS; rewrite ?E224; post_call psegs mm ] end.
  try clear STK. match goal with H : stk psegs _ (ix_lo X) _ |- _ => rename H into STK end.
  lazymatch goal with |- context [crc32_upd 0 ?l] => replace (crc32_upd 0 l) with 4142483145 by (vm_compute; reflexivity) end.
  do 14 zs.
  frame_merge4 FRM.
  itr_groups MUf WMf.
  apply evt_done. split.
  + cbn [IPOST]. eexists. unfold hd_gz_s, r00. eapply ILOOP_intro; ired; [ireg .. |].
    rewrite ECK. close_memE FRM STK ZS GA GT Gl Gw Gc Gwin ARRS LAY IN OUT MU WM.
  + cbn [wof]. unfold PATGz, OBYT, hd_gz_s, r00. ired. rewrite ECK.
    split; [exact HW67|]. split; [exact Pwb|]. split; [exact Phd|].
    split; [left; unfold FLAGS, HCRC; lia|]. split; [left; reflexivity|]. split; [lia|].
    split; [exact HPUT0|]. split; [lia|].
    split; [exact Pwin|]. split; [exact Pin|]. split; [exact Pin1|]. split; [exact Pout|]. split; [exact Pout1|].
    split; [exact HISR|]. split; [| intros _; left; reflexivity].   (* [N6] FLAGS with no bits *)
    split; [exact POB|]. split; [exact POW|]. split; [exact POL|]. split; [reflexivity| exact PHW].
Qed.

(** [N6] HEAD past its NEEDBITS at every wrap 5..7 (rt292        ..       ): with wrap & 2 and the gzip magic,
    head_gz (PATGz), else head_zpath (PATG) *)
Lemma head_core : forall X s c r q ms,
  ILOOPg X (mkW s c r) PC_HEAD_J q ms -> sc12 q = wz (is_wrap s) -> sc26 q = wz (il_NI (ix_L X) + ir_next r) -> sc27 q = wz (il_NI (ix_L X) + ir_next r) ->
  ix_ok X -> REGS c r -> PATG X (mkW s c r) -> is_mode s = HEAD -> 16 <= ir_bits r -> ir_put r = 0 ->
  is_wrap s <> 0 ->   (* [N7] *)
  evt psegs (fun ms' => IPOST X (hd_res s c r) ms' /\ LINV X (wof (hd_res s c r))) ms.
Proof.
  intros X s c r [x5 x6 x7 x8 x12 x13 x14 x15 x16 x17 x26 x27 x28 x30] ms HL E12 E26 E27 XO HREGS HP HM HB16 HPUT0 HW0.
  pose proof HP as (Pw & _). cbn [w_s] in Pw.
  destruct Pw as [Pw0|Pw]; [exfalso; exact (HW0 Pw0)|].   (* [N7] *)
  assert (WR : 5 <= is_wrap s <= 7) by (destruct Pw as [E|[E|E]]; lia).
  assert (WLm : Z.land (is_wrap s) 18446744073709551615 = is_wrap s).
  { change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia. apply Z.mod_small. lia. }
  pose proof (REGS_hold64 c r HREGS) as RH64.
  destruct HL as (m & -> & HMEM). cbn [w_s w_c w_r sc5 sc6 sc7 sc8 sc12 sc13 sc14 sc15 sc16 sc17 sc26 sc27 sc28 sc30] in *. subst x12 x26 x27.
  unfold hd_res. unfold PC_HEAD_J.
  destruct (Z.eqb_spec (Z.land (is_wrap s) 2) 0) as [W2|W2].
  - (* wrap 5: no gzip header *)
    cbn [negb andb].
    zs. rewrite ?WLm, W2. zs. br_true.
    eapply evt_mono.
    + eapply (head_zpath X s c r (mkSC x5 x6 x7 x8 (wz (is_wrap s)) _ x14 x15 x16 x17 (wz (il_NI (ix_L X) + ir_next r)) (wz (il_NI (ix_L X) + ir_next r)) x28 x30));
        [eapply ILOOPg_intro; ired; [ireg .. | exact HMEM] | reflexivity | reflexivity | reflexivity | exact XO | exact HREGS | exact HP | exact HM | exact HB16 | exact HPUT0 | exact HW0].
    + intros ms' (H1 & H2). split; [exact H1| left; exact H2].
  - (* wrap 6 / 7 *)
    assert (W2' : Z.land (is_wrap s) 2 = 2).
    { destruct Pw as [E|[E|E]]; rewrite E in W2 |- *; [exfalso; apply W2; reflexivity| reflexivity| reflexivity]. }
    assert (W67 : is_wrap s = 6 \/ is_wrap s = 7).
    { destruct Pw as [E|[E|E]]; [rewrite E in W2'; discriminate W2'| left; exact E| right; exact E]. }
    cbn [negb andb].
    zs. rewrite ?WLm, W2'. zs. br_false. do 3 zs. br_cases KM.
    + (* not the magic: the zlib path *)
      replace (ir_hold r =? 35615) with false by (symmetry; apply Z.eqb_neq; exact KM).
      eapply evt_mono.
      * eapply (head_zpath X s c r (mkSC x5 x6 x7 x8 (wz (is_wrap s)) _ x14 x15 x16 x17 (wz (il_NI (ix_L X) + ir_next r)) (wz (il_NI (ix_L X) + ir_next r)) x28 x30));
          [eapply ILOOPg_intro; ired; [ireg .. | exact HMEM] | reflexivity | reflexivity | reflexivity | exact XO | exact HREGS | exact HP | exact HM | exact HB16 | exact HPUT0 | exact HW0].
      * intros ms' (H1 & H2). split; [exact H1| left; exact H2].
    + (* the gzip magic 1f 8b *)
      replace (ir_hold r =? 35615) with true by (symmetry; apply Z.eqb_eq; exact KM).
      eapply evt_mono.
      * eapply (head_gz X s c r (mkSC x5 x6 x7 x8 (wz (is_wrap s)) _ x14 x15 x16 x17 (wz (il_NI (ix_L X) + ir_next r)) (wz (il_NI (ix_L X) + ir_next r)) x28 x30));
          [eapply ILOOPg_intro; ired; [ireg .. | exact HMEM] | reflexivity | reflexivity | exact XO | exact HREGS | exact HP | exact HM | exact W67 | exact KM | exact HB16 | exact HPUT0].
      * intros ms' (H1 & H2). split; [exact H1| right; right; exact H2].
Qed.

(** [N7] HEAD at wrap 0 (raw, inflateInit2_ windowBits -15..-9): rt292         lw wrap, beqz to        :
    mode := TYPEDO (s3 - 17),           (sw mode), then the loop head to the dispatch        . No NEEDBITS, no header; the flags
    stay -1 (FLW's raw case) *)
Lemma head_raw : forall X s c r q ms,
  ILOOPg X (mkW s c r) PC_HEAD q ms -> sc26 q = wz (il_NI (ix_L X) + ir_next r) ->
  ix_ok X -> REGS c r -> PATG X (mkW s c r) -> is_mode s = HEAD -> is_wrap s = 0 ->
  evt psegs (fun ms' => IPOST X (ARun tt (mkW (iset_mode s TYPEDO) c r)) ms' /\ PATG X (mkW (iset_mode s TYPEDO) c r)) ms.
Proof.
  intros X s c r [x5 x6 x7 x8 x12 x13 x14 x15 x16 x17 x26 x27 x28 x30] ms HL E26 XO HREGS HP HM HW0.
  pose proof HP as (Pw & Pwb & Phd & Pfl & Pgz & Pwin & Pin & Pin1 & Pout & Pout1 & [PL PHD] & POB). cbn [w_s w_c w_r] in *.
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  assert (HISR : ISR s) by (split; assumption).
  clear RH Rin PL PHD HREGS.
  iarm_openg HL. subst x26. ix_open XO.
  pose proof (av8_zlength (ix_input X) (arr_len (ix_input X)) ltac:(lia)) as LIN.
  pose proof (iout_bytes_length (ix_rest0 X) c (ir_put r) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  open_IST ST. open_isA GA. open_izs ZS. ifineS m.
  unfold PC_HEAD. zs. rewrite HW0. zs. br_true.
  do 6 zs.   (* add, j, sw mode, mv, then the loop's lw / mv to PC_DISPATCH         *)
  itr_groups MUf WMf.
  apply evt_done. split.
  + cbn [IPOST]. eexists. eapply ILOOP_intro; ired; [ireg .. |].
    close_mem jf FRM STK ZS GA GT Gl Gw Gc Gwin ARRS LAY IN OUT MU WM.
  + eapply PATG_step; [exact HP| reflexivity| reflexivity| reflexivity| idtac| unfold TYPEDO, FLAGS, HCRC; cbn; lia| reflexivity ..| idtac].
    * cbn [is_wrap is_flags is_check iset_mode]. destruct Pfl as [F|(F & _)]; [exact F| right; split; [exact HW0| exact F]].
    * exact HISR.
Qed.

(** [N6] the HEAD arm at PATG, every wrap 5..7, with LINV's post (the gzip magic goes to FLAGS, PATGz); [N7] and raw's
    wrap 0 (head_raw) *)
Lemma arm_HEADg_ok : forall flush X w x12 ms,
  ix_flush X = flush -> ILOOP X w PC_HEAD (wz (-3)) x12 ms -> ix_ok X -> WINV w -> ATY (w_s w) -> PATG X w -> is_mode (w_s w) = HEAD ->
  evt psegs (fun ms' => IPOST X (arm_HEAD ivar_ref w) ms' /\ LINV X (wof (arm_HEAD ivar_ref w))) ms.
Proof.
  intros flush X [s c r] x12 ms _ HL XO HW _ HP HM.
  pose proof HW as (HCORE & HREGS & HMF & HWF & HWB). cbn [w_s w_c w_r] in *.
  pose proof HP as (Pw & Pwb & Phd & Pfl & Pgz & Pwin & Pin & Pin1 & Pout & Pout1 & [PL PHD] & POB). cbn [w_s w_c w_r] in *.
  rewrite (arm_HEAD_eq s c r ltac:(rewrite Pwb; pose proof (xo_wb _ XO); lia)).
  destruct Pw as [W0|Pw].
  { (* [N7] raw *)
    rewrite (proj2 (Z.eqb_eq _ _) W0). cbv iota.
    destruct HL as (x5 & x6 & x7 & x13 & x14 & x15 & x16 & x17 & x27 & x28 & x30 & m & -> & HMEM). cbn [w_s w_c w_r] in *.
    eapply evt_mono.
    - eapply (head_raw X s c r (mkSC x5 x6 x7 (wz (-3)) x12 x13 x14 x15 x16 x17 (wz (il_NI (ix_L X) + ir_next r)) x27 x28 x30));
        [eapply ILOOPg_intro; ired; [ireg .. | exact HMEM] | reflexivity | exact XO | exact HREGS | exact HP | exact HM | exact W0].
    - intros ms' (H1 & H2). split; [exact H1| left; exact H2]. }
  assert (HW0 : is_wrap s <> 0) by (destruct Pw as [E|[E|E]]; lia).   (* [N7] *)
  assert (WR : 5 <= is_wrap s <= 7) by (destruct Pw as [E|[E|E]]; lia).
  rewrite HM in HWF. unfold WF in HWF. cbn in HWF. destruct HWF as [HOUT HPUT0].
  replace (is_wrap s =? 0) with false by (symmetry; apply Z.eqb_neq; lia). cbv iota.
  eapply (evt_cut psegs (NBG X s c (NEEDBITS 16 (mkW s c r)) PC_HEAD_J (fun r1 q1 => sc12 q1 = wz (is_wrap s)
               /\ sc26 q1 = wz (il_NI (ix_L X) + ir_next r1) /\ sc27 q1 = wz (il_NI (ix_L X) + ir_next r1)))).
  { destruct HL as (x5 & x6 & x7 & x13 & x14 & x15 & x16 & x17 & x27 & x28 & x30 & m & -> & HMEM). cbn [w_s w_c w_r] in *.
    pose proof HMEM as (_ & _ & [_ ST] & _). open_IST ST. open_isA GA. cbn [w_s] in GA.
    unfold PC_HEAD. zs. zs. br_false.
    eapply (head_nb16 X s c r (mkSC x5 x6 x7 (wz (-3)) (wz (is_wrap s)) x13 x14 x15 x16 x17 (wz (il_NI (ix_L X) + ir_next r)) x27 x28 x30));
      [eapply ILOOPg_intro; ired; [ireg .. | exact HMEM] | reflexivity | reflexivity | exact XO | exact HREGS | exact HP]. }
  intros ms1 [(r1 & q1 & EN & HJ & E12 & E26 & E27)|(r1 & EN & HLV)].
  2:{ rewrite EN. apply evt_done. split; [exact HLV|]. cbn [wof]. left.
      destruct (NBG_leave_facts c 16 s r r1 HREGS ltac:(lia) EN) as (_ & HPL & _). eapply PATG_pulled; [exact HP| exact HPL]. }
  rewrite EN.
  destruct (NEEDBITS_spec c 16 s r HREGS ltac:(lia)) as [(r' & EN' & HREGS1 & HPL & HB16 & _)|(r' & EN' & _)]; [|rewrite EN in EN'; discriminate EN'].
  rewrite EN in EN'. injection EN' as <-.
  destruct HPL as (k & _ & _ & _ & _ & _ & _ & _ & EPUT & ELEFT & _ & EOUT & _).
  assert (HP1 : PATG X (mkW s c r1)) by (eapply PATG_regs; [exact HP| assumption..]).
  exact (head_core X s c r1 q1 ms1 HJ E12 E26 E27 XO HREGS1 HP1 HM HB16 ltac:(rewrite EPUT; exact HPUT0) HW0).
Qed.
