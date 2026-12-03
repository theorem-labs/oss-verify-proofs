(* W5N (                  , N4: inflate at every window 8..15 and the header window 0): copy of                          md5                                 ; module paths of the copied set moved to W5N (                  ). N4's window edits are marked [N4]. *)
(* W5R at 1.4 (                       ,                         after unit-d's               ): copy of                          md5                                 ; module paths of W5P's Z_drep / Z_irep dependents moved to W5R; Z_ZCALLOC / Z_ZCFREE are the harness's 1.4 rt_zalloc         / rt_zfree        . *)
(* w5-carry r2 (unit-d): P/Zg_infl_a_lenext.v, source md5                                 , mover md5                                  *)
(* reloc-w5rt a36f8e312eb1f0a7183ab235aaaf0309 *)
(* W5N at 1.4 (pc-inflate           , round B inflate class,                      ): diff3 merge of live W5N (       's N4 edits) with             's 1.4 W5R port over their common W5R base. *)
(* [comment removed for export] *)
(* reloc_lits: moved to the unpatched link *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import Tac Image ZBridge Arr.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5N.P.Z_ikit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5N.P.Z_infl_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5N.P.Z_infl_defs2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5N.P.Zg_infl_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Z_infl_pure.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Z_infl_pure2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Zh_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5N.P.Z_infl_c_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5N.P.Z_infl_c_pure.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5N.P.Z_infl_c_tab.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5N.P.Z_infl_a_match.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5N.P.Z_infl_a_distext.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5N.P.Zg_infl_t_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5N.P.Zg_infl_a_distext.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.ZProg.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.ZIface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.InflateState.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.InflateArms.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.Inflate.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.RefInflateSafeD.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.RefInflateSafeTY.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.RefInflateArmLib.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.RefInflateOkb.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.Z.RefInflateA_LENEXT.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.Z.RefInflateSafeOK.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.Z.RefInflateSafeOK2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.InffastMem.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.RefInflateSafeH.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require RtImage.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.slia ::= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5N.P.Z_infl_defs.slia_W5N_P_Z_infl_defs. (* slia pin (        applier): winner W5N/P/Z_infl_defs.v *)
Local Notation psegs := RtImage.rt_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Definition PC_LENEXT_J : Z := (symaddr (Symbols.Plain.s_inflate + 0xaa0)%Z).

Definition PC_LENEXT_L : Z := (symaddr (Symbols.Plain.s_inflate + 0x21c)%Z).

Lemma lenext_loop : forall f X s c r0 r n q ms,
  ILOOPh X (mkW s c r0) PC_LENEXT_L q ms ->
  h9 q = wz (ir_have r0) -> h23 q = wz (ir_bits r0) -> h26 q = wz (il_NI (ix_L X) + ir_next r0) ->
  h12 q = wz (ir_have r) -> h13 q = wz n -> h14 q = wz (ir_bits r) -> h16 q = wz (il_NI (ix_L X) + ir_next r) -> h22 q = wz (ir_hold r) ->
  h29 q = wz 30 -> h31 q = wz (-16180) ->
  ix_ok X -> REGS c r -> pulled r0 r -> 0 <= ir_bits r0 -> 0 <= ir_have r0 < 2^31 -> ic_input c = ix_input X -> arr_len (ix_input X) < 2^31 ->
  1 <= n <= 15 -> ir_bits r < n -> n <= ir_bits r + 8 * Z.of_nat f ->
  evt psegs (NBGh X s c r0 (NEEDBITS_k f n (mkW s c r)) n PC_LENEXT_J) ms.
Proof.
  induction f as [|f IH]; intros X s c r0 r n [x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x22 x23 x26 x27 x28 x29 x30 x31] ms
    HL E9 E23 E26 E12 E13 E14 E16 E22 E29 E31 XO HREGS HPL HB0 HH0 Pin Pin1 Hn HB Hf.
  { exfalso. cbn [Z.of_nat] in Hf. lia. }
  destruct HL as (m & -> & HMEM). cbn [w_s w_c w_r h5 h6 h7 h8 h9 h12 h13 h14 h15 h16 h17 h22 h23 h26 h27 h28 h29 h30 h31] in *.
  subst x9 x23 x26 x12 x13 x14 x16 x22 x29 x31.
  pose proof HMEM as ((jf & FRM) & _ & _ & IN & _ & MI & _). unfold iin in IN. unfold iframe_cells in FRM. cbn [w_r] in FRM.
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  pose proof (Rin (ir_next r)) as RBy. pose proof (REGS_hold64 c r HREGS) as RH64.
  pose proof (pulled_cursor r0 r HPL) as (CU1 & CU2 & CU3 & CU4 & CU5).
  destruct (pulled_eqs r0 r HPL) as (EQ1 & EQ2 & EQ3 & EQ4 & EQ5).
  assert (HAV : ir_have r < 2^31) by (rewrite Pin in Rnh; lia).
  unfold PC_LENEXT_L. ix_open XO.
  zs. br_cases K.
  -
    assert (NXT : 0 <= ir_next r < arr_len (ix_input X)) by (rewrite <- Pin; lia).
    destruct (pull_step c r0 r HREGS HB0 HPL ltac:(lia) ltac:(lia)) as (HREGS1 & HPL1 & E1 & E2 & E5 & E6 & E3 & E4 & E7 & E8 & E9' & RH1).
    pose proof (u8ro_read psegs _ _ _ (ir_next r) _ (wa (il_NI (ix_L X) + ir_next r)) IN (av8_nth _ _ _ NXT) ltac:(lia) eq_refl) as RD.
    zs. clear RD. do 7 zs. rewrite <- Pin. rewrite !pull_shift by lia. br_cases K3.
    +
      rewrite (NB_pull f n s c r) by lia.
      eapply (IH X s c r0 (RefInflateArmLib.pullr c r) n);
        [ eapply ILOOPh_intro; ired; [ireg .. | exact HMEM] | cbn [h9 h12 h13 h14 h15 h16 h22 h23 h26 h29 h31] .. | exact XO | exact HREGS1 | exact HPL1
        | exact HB0 | exact HH0 | exact Pin | exact Pin1 | exact Hn | rewrite E6; lia | rewrite E6; rewrite Nat2Z.inj_succ in Hf; lia ];
        first [ reflexivity | rewrite ?E1, ?E2, ?E5, ?E6; ireg ].
    +
      rewrite (NB_pull f n s c r) by lia. rewrite (NB_done f n s c (RefInflateArmLib.pullr c r)) by (rewrite E6; lia).
      zs. apply evt_done. left. eexists (RefInflateArmLib.pullr c r), _. split; [reflexivity|]. split; [eapply ILOOPh_intro; ired; [ireg .. | exact HMEM]|].
      cbn [h12 h13 h14 h15 h22 h29 h31]. rewrite E1, E2, E5, E6. repeat split; ireg.
  -
    assert (H0 : ir_have r = 0) by lia.
    rewrite (NB_dry f n s c r) by lia.
    do 9 zs. rewrite (zx32_small (ir_have r0)) by lia. rewrite Z.shiftl_mul_pow2 by lia.
    apply evt_done. right. exists r. split; [reflexivity|].
    eapply ILEAVE_intro; ired; [ireg .. |].
    eapply IMEML_of_IMEM; [exact HMEM| first [assumption | symmetry; assumption | reflexivity]..].
Qed.

Lemma lenext_nb : forall X s c r q ms,
  ILOOPg X (mkW s c r) PC_LENEXT_NB q ms -> sc13 q = wz (is_extra s) -> sc26 q = wz (il_NI (ix_L X) + ir_next r) ->
  ix_ok X -> REGS c r -> PATG X (mkW s c r) -> 1 <= is_extra s <= 15 ->
  evt psegs (NBGh X s c r (NEEDBITS (is_extra s) (mkW s c r)) (is_extra s) PC_LENEXT_J) ms.
Proof.
  intros X s c r [x5 x6 x7 x8 x12 x13 x14 x15 x16 x17 x26 x27 x28 x30] ms HL E13 E26 XO HREGS HP REX.
  destruct HL as (m & -> & HMEM). cbn [w_s w_c w_r sc5 sc6 sc7 sc8 sc12 sc13 sc14 sc15 sc16 sc17 sc26 sc27 sc28 sc30] in *. subst x13 x26.
  pose proof HMEM as ((jf & FRM) & _). unfold iframe_cells in FRM. cbn [w_r] in FRM.
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  pose proof HP as (_ & _ & _ & _ & _ & _ & Pin & Pin1 & _). cbn [w_s w_c w_r] in *.
  assert (HAV : ir_have r < 2^31) by (rewrite Pin in Rnh; lia).
  unfold PC_LENEXT_NB. ix_open XO. rewrite NB_top.
  zs. br_cases K.
  -
    rewrite (NB_done 8 (is_extra s) s c r) by lia.
    do 3 zs. apply evt_done. left. eexists r, _. split; [reflexivity|]. split; [eapply ILOOPh_intro; ired; [ireg .. | exact HMEM]|].
    cbn [h12 h13 h14 h15 h22 h29 h31]. repeat split; reflexivity.
  - do 3 zs.
    eapply (lenext_loop 8%nat X s c r r (is_extra s));
      [ eapply ILOOPh_intro; ired; [ireg .. | exact HMEM] | cbn [h9 h12 h13 h14 h15 h16 h22 h23 h26 h29 h31] .. | exact XO | exact HREGS
      | apply pulled_refl; [exact Rh| exact (conj RB RH)] | lia | lia | exact Pin | exact Pin1 | exact REX | lia | cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia ];
      reflexivity.
Qed.

Lemma lenext_fin : forall X s c r r1 q ms,
  ILOOPh X (mkW s c r) PC_LENEXT_J q ms ->
  h12 q = wz (ir_have r1) -> h13 q = wz (is_extra s) -> h14 q = wz (ir_bits r1) -> h15 q = wz (il_NI (ix_L X) + ir_next r1) ->
  h22 q = wz (ir_hold r1) -> h29 q = wz 30 -> h31 q = wz (-16180) ->
  ix_ok X -> PATG X (mkW s c r) ->
  ir_in r1 = ir_in r -> ir_out r1 = ir_out r -> ir_ret r1 = ir_ret r -> ir_put r1 = ir_put r -> ir_left r1 = ir_left r ->
  1 <= is_extra s <= 15 -> 1 <= is_length s < 2^16 -> is_extra s <= ir_bits r1 <= 63 -> 0 <= ir_hold r1 < 2^64 ->
  0 <= ir_have r1 < 2^32 -> 0 <= ir_next r1 -> 0 <= ir_put r <= Z.of_nat (length (ix_rest0 X)) ->
  evt psegs (fun ms' => exists x8 x12, ILOOP X (mkW (lx_fin (lx_s s (ir_hold r1))) c (ddrop r1 (is_extra s))) PC_DIST x8 x12 ms') ms.
Proof.
  intros X s c r r1 [x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x22 x23 x26 x27 x28 x29 x30 x31] ms HL E12 E13 E14 E15 E22 E29 E31 XO HP
         EI EO ER EP EL REX RLEN RB1 RH1 RHV1 RN1 RPUT.
  apply (ILOOPh_regs X s c r r1) in HL; [|assumption..].
  iarm_openh HL. subst x12 x13 x14 x15 x22 x29 x31.
  pose proof HP as (_ & Pwb & _ & _ & _ & Pwin & Pin & Pin1 & Pout & Pout1 & _). cbn [w_s w_c w_r] in *.
  ix_open XO. unfold PC_LENEXT_J.
  pose proof (av8_zlength (ix_input X) (arr_len (ix_input X)) ltac:(lia)) as LIN.
  pose proof (iout_bytes_length (ix_rest0 X) c (ir_put r1) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  open_IST ST. open_isA GA. open_isT GT.
  pose proof (munch_refl [(ix_lo X, bv_unsigned (ix_sp X)); (il_As (ix_L X), il_As (ix_L X) + 168); (il_As (ix_L X) + 7160, il_As (ix_L X) + 7176)] m) as MUf.
  pose proof (wmono_refl psegs m) as WMf.
  pose proof (bv_swrap32_range (is_back s)) as RBK. pose proof (sx32_wz_u (is_back s)) as EBK. set (bk := bv_swrap 32 (is_back s)) in *.
  do 4 zs. rewrite EBK. do 4 zs. rewrite clang_mask32 by lia.
  pose proof (land_ones_rng (ir_hold r1) (is_extra s) ltac:(lia)) as RV. set (v := Z.land (ir_hold r1) (Z.ones (is_extra s))) in *.
  assert (RV' : 0 <= v < 32768) by (split; [lia|]; eapply Z.lt_le_trans; [exact (proj2 RV)|]; change 32768 with (2^15); apply Z.pow_le_mono_r; lia).
  clear RV.
  assert (EV : BITSv (ir_hold r1) (is_extra s) = v) by (unfold v; apply BITSv_land; lia).
  do 11 zs. rewrite (land63_small (is_extra s)) by lia.
  itr_groups MUf WMf.
  apply evt_done. eexists _, _. eapply ILOOP_intro; unfold lx_fin, lx_s, ddrop; ired; [ireg .. |].
  apply IMEM_intro; inorm;
  [ exists jf; exact FRM | exact STK | exact ZS
  | constructor; inorm; [unfold isA, isA_cells; inorm; rewrite EV, (wrap32_id (is_length s + v)) by lia; close_cells GA
                        | unfold isT, isT_cells; exists padT; inorm; rewrite EV, (wrap32_id (is_length s + v)) by lia; close_cells GT; unfold bk; apply le4_back_add
                        | exact Gl| exact Gw| exact Gc| exact Gwin| exact ARRS| exact LAY]
  | exact IN | unfold iout; exact OUT | eassumption | exact MU | exact WM ].
Qed.

Lemma lenext_off : forall X s c r q ms,
  ILOOPg X (mkW s c r) PC_LENEXT_OFF q ms -> sc26 q = wz (il_NI (ix_L X) + ir_next r) ->
  ix_ok X -> PATG X (mkW s c r) -> 1 <= is_length s < 2^16 -> 0 <= ir_put r <= Z.of_nat (length (ix_rest0 X)) ->
  evt psegs (fun ms' => exists x8 x12, ILOOP X (mkW (lx_fin s) c r) PC_DIST x8 x12 ms') ms.
Proof.
  intros X s c r [x5 x6 x7 x8 x12 x13 x14 x15 x16 x17 x26 x27 x28 x30] ms HL E26 XO HP RLEN RPUT.
  iarm_openg HL. subst x26.
  pose proof HP as (_ & Pwb & _ & _ & _ & Pwin & Pin & Pin1 & Pout & Pout1 & _). cbn [w_s w_c w_r] in *.
  ix_open XO. unfold PC_LENEXT_OFF.
  pose proof (av8_zlength (ix_input X) (arr_len (ix_input X)) ltac:(lia)) as LIN.
  pose proof (iout_bytes_length (ix_rest0 X) c (ir_put r) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  open_IST ST. open_isA GA. open_isT GT.
  pose proof (munch_refl [(ix_lo X, bv_unsigned (ix_sp X)); (il_As (ix_L X), il_As (ix_L X) + 168); (il_As (ix_L X) + 7160, il_As (ix_L X) + 7176)] m) as MUf.
  pose proof (wmono_refl psegs m) as WMf.
  do 5 zs.
  itr_groups MUf WMf.
  apply evt_done. eexists _, _. eapply ILOOP_intro; unfold lx_fin; ired; [ireg .. |].
  apply IMEM_intro; inorm;
  [ exists jf; exact FRM | exact STK | exact ZS
  | constructor; inorm; [unfold isA, isA_cells; inorm; close_cells GA | unfold isT, isT_cells; exists padT; inorm; close_cells GT
                        | exact Gl| exact Gw| exact Gc| exact Gwin| exact ARRS| exact LAY]
  | exact IN | unfold iout; exact OUT | eassumption | exact MU | exact WM ].
Qed.

Section LenExt.
Hypothesis DIST_CORE : dist_core_stmt.

Lemma lenext_core_on : forall X w q ms,
  ILOOPg X w PC_LENEXT_NB q ms -> sc13 q = wz (is_extra (w_s w)) -> sc26 q = wz (il_NI (ix_L X) + ir_next (w_r w)) ->
  ix_ok X -> WINV w -> PATG X w -> is_mode (w_s w) = LENEXT -> is_extra (w_s w) <> 0 ->
  evt psegs (fun ms' => IPOST X (arm_LENEXT ivar_ref w) ms' /\ PATG X (wof (arm_LENEXT ivar_ref w))) ms.
Proof.
  intros X [s c r] q ms HL E13 E26 XO HW HP HM NE0. cbn [w_s w_c w_r] in *.
  pose proof HW as (HCORE & HREGS & HMF & HWF & HWB). cbn [w_s w_c w_r] in *.
  rewrite HM in HMF. unfold MF in HMF. cbn in HMF. destruct HMF as (_ & _ & _ & REX & RLEN).
  pose proof HP as (Pw & Pwb & Phd & Pfl & Pgz & Pwin & Pin & Pin1 & Pout & Pout1 & Pisr & POBY). cbn [w_s w_c w_r] in *.
  assert (Pf0 : FLW (is_wrap s) (is_flags s) (is_check s)) by (destruct Pfl as [Pf|(Pf & [E|E] & _)]; [exact Pf| |]; rewrite HM in E; discriminate E).
  rewrite (arm_LENEXT_on s c r NE0).
  eapply evt_cut; [exact (lenext_nb X s c r q ms HL E13 E26 XO HREGS HP ltac:(lia))|].
  intros ms1 [(r1 & q1 & EN & HJ & E12 & E13' & E14 & E15 & E22 & E29 & E31)|(r1 & EN & HLV)].
  2:{ rewrite EN. apply evt_done. split; [exact HLV|]. cbn [wof].
      destruct (NBG_leave_facts c (is_extra s) s r r1 HREGS ltac:(lia) EN) as (_ & HPL & _). eapply PATG_pulled; [exact HP| exact HPL]. }
  rewrite EN.
  assert (HN : lenext_next (mkW s c r) = Some (mkW (lx_fin (lx_s s (ir_hold r1))) c (ddrop r1 (is_extra s)))).
  { unfold lenext_next. cbn [w_s w_c w_r]. replace (is_extra s =? 0) with false by (symmetry; apply Z.eqb_neq; exact NE0). rewrite EN. reflexivity. }
  destruct (lenext_next_WINV _ _ HW HM HN) as [HW2 HM2].
  destruct (NBG_run_facts c (is_extra s) s r r1 HREGS ltac:(lia) EN) as (HREGS1 & HPL & HBX & _).
  destruct (nbG_r1_facts c r r1 (is_extra s) HREGS1 HPL HBX) as (EI & EO & ER & EP & EL & RB1 & RH1 & RHV1 & RN1).
  assert (HP2 : PATG X (mkW (lx_fin (lx_s s (ir_hold r1))) c (ddrop r1 (is_extra s)))).
  { eapply PATG_step; [exact HP| reflexivity| reflexivity| reflexivity| first [exact Pf0| left; exact Pf0]| unfold lx_fin; cbn [is_mode iset_mode]; unfold DIST, FLAGS, HCRC; lia| reflexivity| reflexivity| reflexivity| exact EP| reflexivity| exact EO| exact EL| reflexivity|]. exact Pisr. }
  eapply evt_cut.
  { destruct HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & _).
    exact (lenext_fin X s c r r1 q1 ms1 HJ E12 E13' E14 E15 E22 E29 E31 XO HP EI EO ER EP EL ltac:(lia) RLEN RB1 RH1 RHV1 RN1 ltac:(lia)). }
  intros ms2 (x8' & x12' & H2). exact (DIST_CORE X _ x8' x12' ms2 H2 XO HW2 HP2 HM2).
Qed.

Lemma lenext_core_off : forall X w q ms,
  ILOOPg X w PC_LENEXT_OFF q ms -> sc26 q = wz (il_NI (ix_L X) + ir_next (w_r w)) ->
  ix_ok X -> WINV w -> PATG X w -> is_mode (w_s w) = LENEXT -> is_extra (w_s w) = 0 ->
  evt psegs (fun ms' => IPOST X (arm_LENEXT ivar_ref w) ms' /\ PATG X (wof (arm_LENEXT ivar_ref w))) ms.
Proof.
  intros X [s c r] q ms HL E26 XO HW HP HM E0. cbn [w_s w_c w_r] in *.
  pose proof HW as (HCORE & HREGS & HMF & HWF & HWB). cbn [w_s w_c w_r] in *.
  rewrite HM in HMF. unfold MF in HMF. cbn in HMF. destruct HMF as (_ & _ & _ & REX & RLEN).
  pose proof HP as (Pw & Pwb & Phd & Pfl & Pgz & Pwin & Pin & Pin1 & Pout & Pout1 & Pisr & POBY). cbn [w_s w_c w_r] in *.
  assert (Pf0 : FLW (is_wrap s) (is_flags s) (is_check s)) by (destruct Pfl as [Pf|(Pf & [E|E] & _)]; [exact Pf| |]; rewrite HM in E; discriminate E).
  rewrite (arm_LENEXT_off s c r E0).
  assert (HN : lenext_next (mkW s c r) = Some (mkW (lx_fin s) c r)).
  { unfold lenext_next. cbn [w_s w_c w_r]. rewrite E0. reflexivity. }
  destruct (lenext_next_WINV _ _ HW HM HN) as [HW2 HM2].
  assert (HP2 : PATG X (mkW (lx_fin s) c r)).
  { eapply PATG_step; [exact HP| reflexivity| reflexivity| reflexivity| first [exact Pf0| left; exact Pf0]| unfold lx_fin; cbn [is_mode iset_mode]; unfold DIST, FLAGS, HCRC; lia| reflexivity..|]. exact Pisr. }
  eapply evt_cut.
  { destruct HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & _). exact (lenext_off X s c r q ms HL E26 XO HP RLEN ltac:(lia)). }
  intros ms2 (x8' & x12' & H2). exact (DIST_CORE X _ x8' x12' ms2 H2 XO HW2 HP2 HM2).
Qed.

Lemma arm_LENEXT_of : forall flush, arm_stmtg flush LENEXT PC_LENEXT (arm_LENEXT ivar_ref).
Proof.
  intros flush X [s c r] x12 ms _ HL XO HW _ HP HM. cbn [w_s] in HM.
  pose proof HW as (_ & _ & HMF & _). cbn [w_s w_c w_r] in HMF. rewrite HM in HMF. unfold MF in HMF. cbn in HMF. destruct HMF as (_ & _ & _ & REX & _).
  destruct (Z.eq_dec (is_extra s) 0) as [E0|NE0].
  - eapply (evt_cut psegs (fun ms1 => exists q, ILOOPg X (mkW s c r) PC_LENEXT_OFF q ms1 /\ sc26 q = wz (il_NI (ix_L X) + ir_next r))).
    2:{ intros ms1 (q & H1 & E26). exact (lenext_core_off X _ q ms1 H1 E26 XO HW HP HM E0). }
    destruct HL as (x5 & x6 & x7 & x13 & x14 & x15 & x16 & x17 & x27 & x28 & x30 & m & -> & HMEM). cbn [w_s w_c w_r] in *.
    pose proof HMEM as (_ & _ & [_ ST] & _). open_IST ST. open_isA GA. cbn [w_s] in GA.
    unfold PC_LENEXT. zs. rewrite E0. zs. br_false. zs.
    apply evt_done. eexists. split; [eapply ILOOPg_intro; ired; [ireg .. | exact HMEM]|]. reflexivity.
  - eapply (evt_cut psegs (fun ms1 => exists q, ILOOPg X (mkW s c r) PC_LENEXT_NB q ms1 /\ sc13 q = wz (is_extra s) /\ sc26 q = wz (il_NI (ix_L X) + ir_next r))).
    2:{ intros ms1 (q & H1 & E13 & E26). exact (lenext_core_on X _ q ms1 H1 E13 E26 XO HW HP HM NE0). }
    destruct HL as (x5 & x6 & x7 & x13 & x14 & x15 & x16 & x17 & x27 & x28 & x30 & m & -> & HMEM). cbn [w_s w_c w_r] in *.
    pose proof HMEM as (_ & _ & [_ ST] & _). open_IST ST. open_isA GA. cbn [w_s] in GA.
    unfold PC_LENEXT. do 2 zs. br_true.
    apply evt_done. eexists. split; [eapply ILOOPg_intro; ired; [ireg .. | exact HMEM]|]. cbn [sc13 sc26]. split; reflexivity.
Qed.
End LenExt.
