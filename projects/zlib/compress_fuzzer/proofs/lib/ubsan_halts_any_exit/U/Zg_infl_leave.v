(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the binaries of zlib/compress_fuzzer. *)


From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.P Require Zg_infl_leave.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.U Require Import Z_ikit Z_infl_defs Zg_infl_defs Z_infl_pure Z_infl_pure2 Zg_infl_pure Z_adler32 Zh_kit Z_ukit Zg_infl_iface Z_infl_leave.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.Z Require Import ZIface ZChkAdl AdlerModel InflateState InflateArms Inflate RefInflateSafeD RefInflateSafeTY RefInflateArmLib RefInflateArms RefInflateSafeS2 RefInflateSafeOK3 RefInflate_runA DeflateLz.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit Require KReplay.
(* kr_t_Zg_infl_leave: the encoded 1.3.1 proofs, dropped with them *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Lemma iout_slice_bytes : forall m L rest0 c put a k, iout m L rest0 c put -> 0 <= a -> 0 <= k -> a + k <= put -> put <= Z.of_nat (length rest0) ->
  bytes_at usegs m (il_NO L + a) (map (Z_to_bv 8) (arr_slice (ic_outbuf c) a k)).
Proof.
  intros m L rest0 c put a k H Ha Hk Hak Hp.
  pose proof (iout_prefix_bytes m L rest0 c put H ltac:(lia)) as HB.
  rewrite <- (av8_sub (ic_outbuf c) put a k) by lia.
  rewrite <- (firstn_skipn (Z.to_nat a) (av8 (ic_outbuf c) put)) in HB. apply bytes_at_app in HB. destruct HB as [_ HB].
  rewrite length_firstn, av8_length, Nat.min_l in HB by lia.
  rewrite <- (firstn_skipn (Z.to_nat k) (skipn _ _)) in HB. apply bytes_at_app in HB. destruct HB as [HB _].
  replace (il_NO L + a) with (il_NO L + Z.of_nat (Z.to_nat a)) by lia. exact HB.
Qed.

Definition bZ_map8 := OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.P.Zg_infl_leave.bZ_map8.
Definition bZ_slice := OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.P.Zg_infl_leave.bZ_slice.

Lemma bne_helper : forall a b, 0 <= a <= 63 -> 0 <= b <= 1000000 -> bv_swrap 32 (a + Z.land b 18446744073709551615) = a + b.
Proof. intros a b Ha Hb. rewrite (land_ones64 b) by lia. rewrite (bv_swrap32_id (a + b)) by lia. reflexivity. Qed.

Lemma bne_helper2 : forall a b, 0 <= a <= 1000000 -> 0 <= b <= 1000000 -> bv_swrap 32 (a + Z.land b 18446744073709551615) = a + b.
Proof. intros a b Ha Hb. rewrite (land_ones64 b) by lia. rewrite (bv_swrap32_id (a + b)) by lia. reflexivity. Qed.

Ltac stepto_lv := lazymatch goal with |- evt _ _ (MS _ _ (Z_to_bv 64 137492) _ _ _ _) => idtac | _ => zs; stepto_lv end.

Ltac stepto_adl := lazymatch goal with |- evt _ _ (MS _ _ ?p _ _ _ _) => lazymatch p with context [110652] => idtac | _ => zs; stepto_adl end end.

Section Leave.
Hypothesis ADLER32 : adler32_stmt.

Lemma adler32_callG : forall (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (adler B len lo : Z) (d : list byte),
  0 <= adler < 2^64 -> 0 < B -> B + Z.of_nat (length d) < 2^63 -> Z.of_nat (length d) < 2^32 ->
  bytes_at usegs m B d -> mem_inv usegs m ->
  stk usegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 128 -> bv_unsigned sp < 2^63 -> (B + Z.of_nat (length d) <= lo \/ bv_unsigned sp <= B) ->
  len = Z.of_nat (length d) ->
  evt usegs (adler32_postS ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc (adler32_z_spec adler B d) lo m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz adler) (wz B) (wz len) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz Z_ADLER32) fc None m (seg_rom usegs)).
Proof. intros. subst. apply ADLER32; assumption. Qed.

Lemma leave_preG : forall X w ms,
  ILEAVE X w ms -> ix_ok X -> WINV w -> ATY (w_s w) -> PATG X w ->
  ir_in (w_r w) = arr_len (ic_input (w_c w)) ->
  evt usegs (fun ms' => exists x12, ILVT (ix_W X) X (lv_w w) PC_LV_WIN (wz (is_mode (w_s w))) x12 (wz (il_S (ix_L X))) (wz (is_wsize (w_s w)))
                  (wz (ir_out (w_r w) - ir_left (w_r w))) ms') ms.
Proof using ADLER32.
  intros X [s c r] ms HL XO HW HA HP EIN. unfold lv_w. cbn [w_s w_c w_r] in *.
  pose proof (okL_WINV 0 _ HW HA) as HOK.
  pose proof HW as (HCORE & HREGS & HMF & HWF & HWB). cbn [w_s w_c w_r] in *.
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  pose proof HP as (Pw & Pwb & Phd & Pfl & Pgz & Pwin & Pin & Pin1 & Pout & Pout1 & [PL PHD] & (POB & POW & POL & PNP & PHW) & Pbk). cbn [w_s w_c w_r] in *.
  assert (RH64 : 0 <= ir_hold r < 2^64).
  { split; [lia|]. eapply Z.lt_le_trans; [exact (proj2 RH)|]. apply Z.pow_le_mono_r; lia. }
  assert (RM : HEAD <= is_mode s <= MEM) by exact (MF_mode_range _ _ _ _ HMF). unfold HEAD, MEM in RM.
  assert (RL : 0 <= is_last s <= 1) by lia.
  assert (RWS : 0 <= is_wsize s <= 32768).
  { destruct HCORE as (_ & _ & C3 & _ & _ & _ & C7 & _). destruct (Z.eq_dec (is_wsize s) 0) as [E|NE]; [lia|].
    rewrite (C3 NE), Pwb. change (shl32 1 15) with 32768. lia. }
  assert (RIN : 0 <= ir_in r < 2^31 /\ ir_in r - ir_have r = ir_next r) by (rewrite Pin in *; lia).
  destruct RIN as [RIN EIH].
  set (o := ir_out r - ir_left r) in *.
  assert (RPUT : ir_put r < 2^31) by (rewrite Pout in Rpl; lia).
  assert (RO : 0 <= o <= ir_put r) by exact POL.
  rewrite lv_pre_shape. cbv zeta.
  assert (EW : is_wrap (s_rest s r) = 5) by exact Pw.
  assert (EO : wrap32 (ir_out r - ic_avail_out (c_rest c r)) = o) by (cbn [c_rest ic_avail_out icset_avail_in icset_next_in icset_avail_out]; fold o; apply wrap32_id; lia).
  assert (EI : wrap32 (ir_in r - ic_avail_in (c_rest c r)) = ir_next r) by (cbn [c_rest ic_avail_in icset_avail_in]; rewrite EIN, <- Rnh; replace (ir_next r + ir_have r - ir_have r) with (ir_next r) by lia; apply wrap32_id; lia).
  rewrite EO, EI, EW. change (Z.land 5 4 =? 0) with false. cbn [negb andb].
  clear RH Rin HCORE HMF HWB PL PHD HREGS.
  destruct HL as (x1 & x5 & x6 & x7 & x10 & x12 & x14 & x15 & x16 & x17 & x19 & x20 & x21 & x23 & x28 & x29 & x30 & x31 & m & -> & (retw & jf & FRM) & STK & [ZS ST] & IN & OUT & MI & MU & WM).
  unfold iframe_cells in FRM; unfold iin in IN; unfold iout in OUT; unfold ix_W in MU; cbn [w_s w_c w_r] in *.
  ix_open XO.
  pose proof (av8_zlength (ix_input X) (arr_len (ix_input X)) ltac:(lia)) as LIN.
  pose proof (iout_bytes_length (ix_rest0 X) c (ir_put r) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  open_IST ST. open_isA GA. open_izs ZS. ifineS m.
  unfold PC_LEAVE. destruct FRM as [jq FRM].
  pose proof FRM as FRM0.
  rd_sub FRM 112%nat 0%nat 8%nat.
  zs.
  rd_sub FRM 88%nat 0%nat 8%nat.
  zs.
  zs.
  rd_sub FRM 72%nat 0%nat 8%nat.
  zs.
  zs.
  rd_sub ZS 16%nat 0%nat 8%nat.
  zs.
  rd_sub ZS 40%nat 0%nat 8%nat.
  zs.
  zs. zs. zs. zs. zs. zs.
  zs. zs. zs. zs. zs. zs.
  rd_sub GA 48%nat 0%nat 8%nat.
  zs.
  rd_sub GA 16%nat 0%nat 1%nat.
  zs.
  zs. zs. zs. zs. zs.
  zs. rewrite Pw. change (Z.land (bv_unsigned (zx8 (wz 5))) 4) with 4. br_false. zs. br_cases K.
  -
    assert (EO0 : o = 0) by lia. rewrite EO0 in *. change (0 =? 0) with true. cbn [negb].
    rd_sub GA 12%nat 0%nat 4%nat. zs.
    rd_sub GA 104%nat 0%nat 4%nat. zs.
    zs. zs. zs. zs.
    assert (HSH : Z.shiftl (Z.b2z (0 <? is_last s)) 6 = 0 \/ Z.shiftl (Z.b2z (0 <? is_last s)) 6 = 64)
      by (destruct (0 <? is_last s); [right|left]; reflexivity).
    rewrite (bne_helper (ir_bits r) (Z.shiftl (Z.b2z (0 <? is_last s)) 6)) by (pose proof (zb_b2z_range (0 <? is_last s)); rewrite ?b2z_shl; lia).
    set (SH := Z.shiftl (Z.b2z (0 <? is_last s)) 6) in *. clearbody SH.
    repeat (try zs).
    rewrite (bv_eqb_refl (wz (ir_bits r + SH))). cbn [negb].
    rd_sub GA 8%nat 0%nat 4%nat. zs.
    repeat (try zs).
    assert (HSH2 : Z.shiftl (Z.b2z (Z.lxor (is_mode s) 16191 <? 1)) 7 = 0 \/ Z.shiftl (Z.b2z (Z.lxor (is_mode s) 16191 <? 1)) 7 = 128)
      by (destruct (Z.lxor (is_mode s) 16191 <? 1); [right|left]; reflexivity).
    rewrite (bne_helper2 (ir_bits r + SH) (Z.shiftl (Z.b2z (Z.lxor (is_mode s) 16191 <? 1)) 7)) by (pose proof (zb_b2z_range (Z.lxor (is_mode s) 16191 <? 1)); rewrite ?b2z_shl; lia).
    set (SH2 := Z.shiftl (Z.b2z (Z.lxor (is_mode s) 16191 <? 1)) 7) in *. clearbody SH2.
    rewrite (bv_eqb_refl (wz (ir_bits r + SH + SH2))). cbn [negb].
    repeat (try zs).
    assert (HSH3 : Z.shiftl (Z.lor (Z.b2z (Z.lxor (is_mode s) 16199 <? 1)) (Z.b2z (Z.lxor (is_mode s) 16194 <? 1))) 8 = 0 \/ Z.shiftl (Z.lor (Z.b2z (Z.lxor (is_mode s) 16199 <? 1)) (Z.b2z (Z.lxor (is_mode s) 16194 <? 1))) 8 = 256)
      by (destruct (Z.lxor (is_mode s) 16199 <? 1); destruct (Z.lxor (is_mode s) 16194 <? 1); first [left; reflexivity | right; reflexivity]).
    rewrite (bne_helper2 (ir_bits r + SH + SH2) (Z.shiftl (Z.lor (Z.b2z (Z.lxor (is_mode s) 16199 <? 1)) (Z.b2z (Z.lxor (is_mode s) 16194 <? 1))) 8)) by (destruct HSH3 as [E|E]; rewrite ?E; lia).
    set (SH3 := Z.shiftl (Z.lor (Z.b2z (Z.lxor (is_mode s) 16199 <? 1)) (Z.b2z (Z.lxor (is_mode s) 16194 <? 1))) 8) in *. clearbody SH3.
    rewrite (bv_eqb_refl (wz (ir_bits r + SH + SH2 + SH3))). cbn [negb].
    stepto_lv.
    itr_groups MUf WMf.
    assert (EOZ : ir_out r - ir_left r = 0) by (unfold o in EO0; lia).
    assert (EIN2 : Z.land (ir_next r) 4294967295 = ir_next r) by (replace 4294967295 with (Z.ones 32) by reflexivity; rewrite Z.land_ones by lia; apply Z.mod_small; lia).
    rewrite EIH, EIN2 in ZS. rewrite EOZ, Z.land_0_l in ZS.
    apply evt_done. cbn beta. eexists _. unfold s_rest, c_rest. cbn [fst snd]. rewrite EOZ. eapply ILVT_intro; ired; [ireg .. |].
    apply IMEMLW_of_IMEML. apply IMEML_intro; inorm.
    + unfold iframeL. exists retw, jf, jq. exact FRM0.
    + exact STK.
    + eexists _, _, _, _, _; unfold izs_call_cells, izs_priv_cells, Z_ZCALLOC, Z_ZCFREE; cbn [app]; inorm.
      rewrite ?Z.add_0_r, ?Z.add_0_l. rewrite !wz_wrap64. close_cells ZS.
      all: match goal with |- ?G => fail 0 "ZLEFT:" G end.
    + constructor; inorm.
      all: first [ (unfold isA, isA_cells; inorm; rewrite !wz_wrap64; close_cells GA) | exact GT | exact Gl | exact Gw | exact Gc | exact Gwin | exact ARRS | exact LAY | (match goal with |- ?G => fail 0 "UNSOLVED:" G end) ].
      all: rewrite ?EOZ, ?Z.land_0_l; try reflexivity.
      all: match goal with |- ?G => fail 0 "LEFT:" G end.
    + exact IN.
    + unfold iout. rewrite (iout_bytes_ext _ _ c) by reflexivity. exact OUT.
    + eassumption.
    + exact MU.
    + exact WM.
  -
    assert (EO1 : 0 < o) by lia.
    assert (Pf0 : is_flags s = 0) by (destruct Pfl as [Pf|(_ & _ & _ & Pf)]; [exact Pf| exfalso; lia]).
    assert (HCK : adler_canon (is_check s)).
    { apply leave_okb_ok; [| rewrite Pw; discriminate| exact Pf0].
      unfold okL in HOK. cbn [w_s] in HOK.
      destruct ((is_mode s =? DICT) || (is_mode s =? MEM) || (is_mode s =? SYNC)) eqn:EM; [|apply andb_prop in HOK; exact (proj1 HOK)].
      exfalso. apply orb_prop in EM. destruct EM as [EM|EM]; [apply orb_prop in EM; destruct EM as [EM|EM]|]; apply Z.eqb_eq in EM.
      - pose proof (NOPUTb_false _ _ PNP (or_intror (or_introl EM))). lia.
      - pose proof (NOPUTb_false _ _ PNP (or_intror (or_intror EM))). lia.
      - rewrite EM in RM. unfold SYNC in RM. lia. }
    destruct HCK as (CK1 & CK2 & CK3).
    pose proof (iout_slice_bytes _ _ _ _ _ (ir_put r - o) o OUT ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as BY.
    assert (LSL : Z.of_nat (length (map (Z_to_bv 8) (arr_slice (ic_outbuf c) (ir_put r - o) o))) = o).
    { rewrite length_map. unfold arr_slice. rewrite arr_slice_nat_length. lia. }
    replace (o =? 0) with false by (symmetry; apply Z.eqb_neq; lia). cbn [negb].
    assert (EV : UPDATE_CHECK_bytes (s_rest s r) (is_check (s_rest s r)) (arr_slice (ic_outbuf (c_rest c r)) (ic_next_out (c_rest c r) - o) o)
                 = adler32_z_spec (is_check s) (il_NO (ix_L X) + (ir_put r - o)) (map (Z_to_bv 8) (arr_slice (ic_outbuf c) (ir_put r - o) o))).
    { unfold UPDATE_CHECK_bytes, s_rest, c_rest. ired. rewrite Pf0. cbn [Z.eqb negb]. unfold iadler32_upd.
      rewrite (adler32_z_spec_any (is_check s) _ _ (conj CK1 (conj CK2 CK3))) by lia.
      rewrite bZ_slice by (first [lia | intros i Hi; apply POB; lia]). reflexivity. }
    rewrite EV.
    repeat (try zs). rewrite Pf0. repeat (try zs).
    lazymatch goal with |- evt _ _ (MS _ _ (if _ then _ else _) _ _ _ _) => idtac | _ => fail 0 "NOIF" end.
    br_true. repeat (try zs).
    unfold o in RO, EO1.
    assert (HM : Z.land (ir_out r - ir_left r) 4294967295 = ir_out r - ir_left r) by (replace 4294967295 with (Z.ones 32) by reflexivity; rewrite Z.land_ones by lia; apply Z.mod_small; lia).
    assert (C1 : (il_NO (ix_L X) + ir_put r <? ir_out r - ir_left r) = false) by (apply Z.ltb_ge; lia).
    assert (C2 : (0 <? il_NO (ix_L X) + ir_put r) = true) by (apply Z.ltb_lt; lia).
    assert (HL0 : 0 <= Z.lxor (il_NO (ix_L X) + ir_put r) (ir_out r - ir_left r)) by (apply Z.lxor_nonneg; split; intros; lia).
    assert (HL1 : Z.lxor (il_NO (ix_L X) + ir_put r) (ir_out r - ir_left r) <> 0).
    { intro HZ. pose proof (proj1 (Z.lxor_eq_0_iff _ _) HZ) as HE. exfalso. lia. }
    assert (C3 : (Z.lxor (il_NO (ix_L X) + ir_put r) (ir_out r - ir_left r) <? 1) = false).
    { apply Z.ltb_ge. generalize HL0 HL1. generalize (Z.lxor (il_NO (ix_L X) + ir_put r) (ir_out r - ir_left r)) as L. intros L H0 H1. lia. }
    rewrite HM, C1, C2, C3.
    lazymatch goal with |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => replace c with false by (vm_compute; try reflexivity) end.
    cbv iota.
    stepto_adl.
    replace (il_NO (ix_L X) + ir_put r + - o) with (il_NO (ix_L X) + (ir_put r - o)) by lia.
    assert (E256 : bv_unsigned (wz (bv_unsigned (ix_sp X) + -256)) = bv_unsigned (ix_sp X) + -256) by (apply unsigned_lit; lia).
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
      eapply evt_cut;
      [ eapply adler32_callG; [lia| lia| rewrite LSL; lia| rewrite LSL; lia| exact BY| eassumption| rewrite E256; exact STK| rewrite E256; lia| rewrite E256; lia
                            | rewrite LSL; lia| rewrite LSL; reflexivity]
      | cbv beta; unfold adler32_postS; rewrite ?E256; post_call usegs mm ] end.
    try clear STK. match goal with H : stk usegs _ (ix_lo X) _ |- _ => rename H into STK end.
    repeat (try zs).
    assert (HSH : Z.shiftl (Z.b2z (0 <? is_last s)) 6 = 0 \/ Z.shiftl (Z.b2z (0 <? is_last s)) 6 = 64)
      by (destruct (0 <? is_last s); [right|left]; reflexivity).
    rewrite (bne_helper (ir_bits r) (Z.shiftl (Z.b2z (0 <? is_last s)) 6)) by (pose proof (zb_b2z_range (0 <? is_last s)); rewrite ?b2z_shl; lia).
    set (SH := Z.shiftl (Z.b2z (0 <? is_last s)) 6) in *. clearbody SH.
    repeat (try zs).
    rewrite (bv_eqb_refl (wz (ir_bits r + SH))). cbn [negb].
    rd_sub GA 8%nat 0%nat 4%nat. zs.
    repeat (try zs).
    assert (HSH2 : Z.shiftl (Z.b2z (Z.lxor (is_mode s) 16191 <? 1)) 7 = 0 \/ Z.shiftl (Z.b2z (Z.lxor (is_mode s) 16191 <? 1)) 7 = 128)
      by (destruct (Z.lxor (is_mode s) 16191 <? 1); [right|left]; reflexivity).
    rewrite (bne_helper2 (ir_bits r + SH) (Z.shiftl (Z.b2z (Z.lxor (is_mode s) 16191 <? 1)) 7)) by (pose proof (zb_b2z_range (Z.lxor (is_mode s) 16191 <? 1)); rewrite ?b2z_shl; lia).
    set (SH2 := Z.shiftl (Z.b2z (Z.lxor (is_mode s) 16191 <? 1)) 7) in *. clearbody SH2.
    rewrite (bv_eqb_refl (wz (ir_bits r + SH + SH2))). cbn [negb].
    repeat (try zs).
    assert (HSH3 : Z.shiftl (Z.lor (Z.b2z (Z.lxor (is_mode s) 16199 <? 1)) (Z.b2z (Z.lxor (is_mode s) 16194 <? 1))) 8 = 0 \/ Z.shiftl (Z.lor (Z.b2z (Z.lxor (is_mode s) 16199 <? 1)) (Z.b2z (Z.lxor (is_mode s) 16194 <? 1))) 8 = 256)
      by (destruct (Z.lxor (is_mode s) 16199 <? 1); destruct (Z.lxor (is_mode s) 16194 <? 1); first [left; reflexivity | right; reflexivity]).
    rewrite (bne_helper2 (ir_bits r + SH + SH2) (Z.shiftl (Z.lor (Z.b2z (Z.lxor (is_mode s) 16199 <? 1)) (Z.b2z (Z.lxor (is_mode s) 16194 <? 1))) 8)) by (destruct HSH3 as [E|E]; rewrite ?E; lia).
    set (SH3 := Z.shiftl (Z.lor (Z.b2z (Z.lxor (is_mode s) 16199 <? 1)) (Z.b2z (Z.lxor (is_mode s) 16194 <? 1))) 8) in *. clearbody SH3.
    rewrite (bv_eqb_refl (wz (ir_bits r + SH + SH2 + SH3))). cbn [negb].
    stepto_lv.
    itr_groups MUf WMf.
    assert (EIN2 : Z.land (ir_next r) 4294967295 = ir_next r) by (replace 4294967295 with (Z.ones 32) by reflexivity; rewrite Z.land_ones by lia; apply Z.mod_small; lia).
    rewrite EIH, EIN2 in ZS.
    apply evt_done. cbn beta. eexists _. unfold s_rest, c_rest. cbn [fst snd]. eapply ILVT_intro; ired; [ireg .. |].
    apply IMEMLW_of_IMEML. apply IMEML_intro; inorm.
    + unfold iframeL. exists retw, jf, jq. exact FRM.
    + exact STK.
    + eexists _, _, _, _, _; unfold izs_call_cells, izs_priv_cells, Z_ZCALLOC, Z_ZCFREE; cbn [app]; inorm.
      rewrite ?Z.add_0_r, ?Z.add_0_l. rewrite !wz_wrap64. close_cells ZS.
      all: match goal with |- ?G => fail 0 "ZLEFT:" G end.
    + constructor; inorm.
      all: first [ (unfold isA, isA_cells; inorm; rewrite !wz_wrap64; close_cells GA) | exact GT | exact Gl | exact Gw | exact Gc | exact Gwin | exact ARRS | exact LAY | (match goal with |- ?G => fail 0 "UNSOLVED:" G end) ].
      all: try reflexivity.
      all: match goal with |- ?G => fail 0 "LEFT:" G end.
    + exact IN.
    + unfold iout. rewrite (iout_bytes_ext _ _ c) by reflexivity. exact OUT.
    + eassumption.
    + exact MU.
    + exact WM.
Qed.
End Leave.
