(*         restore_r1: the       TACTIC text restored over         's conv_large_r1 text; hex and decimal literals moved old ubsan link -> v6 by reloc_map_r3 *)
(* W5W at 1.4 (                  , DEV;                     ): the 1.3.1 W5W text W5W/Z_infl_a_match.v re-based onto route Z's 1.4 W5U/U text W5U/Z_infl_a_match.v by declaration blocks (base = the 1.3.1 U text W5V/Z_infl_a_match.v). NOT A DELIVERABLE until checked. *)
(* W5W (                  , the UBSan bridge):        's N4 step (W5N/P/Z_infl_a_match.v md5                                  over W5R/P/Z_infl_a_match.v) on W5V/U/Z_infl_a_match.v md5                                 , by declaration blocks: blocks N4 left as they were keep W5V's text (KReplay records); blocks N4 changed are W5N's, renamed to the U trees and marked [N4->U] (                 r2). *)
(* W5V (                  , the UBSan bridge): copy of                        md5                                 ; module paths of W5U's Z_drep / Z_irep dependents moved to W5V; in W5V, Z_ZCALLOC / Z_ZCFREE are the stream's allocator words, the harness's rt_zalloc         / rt_zfree         (             , after unit-d's                     ). *)
(* kreplay: replayed numerals moved to the unpatched link *)
(* w5u-carry (       ): U/Z_infl_a_match.v, source md5                                  *)
(* reloc-w5rtu                                  *)
(* [comment removed for export] *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge Arr.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Z_ikit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Z_infl_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_ukit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_infl_pure.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_infl_pure2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Zh_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Z_infl_c_pure.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.ZProg.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.ZIface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.InflateState.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.InflateArms.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.Inflate.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.RefInflateSafeD.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.RefInflateSafeTY.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.RefInflateArmLib.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.RefInflateOkb.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5P.Z.RefInflateA_MATCH1.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.KReplay.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W Require RtImageU.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Z_infl_defs2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W Require RtImage.
Local Notation usegs := RtImageU.rtu_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib.Step.slia ::=
  first [ exact I | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Z_infl_defs.k1i_isep_fast | k1_zsep_fast
        | solve [ repeat (match goal with |- _ /\ _ => split end);
                  first [ exact I | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Z_infl_defs.k1i_isep_fast | k1_zsep_fast | lia
                        | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Z_infl_defs.isep | zsep ] ]
        | lia ].

Definition PC_MATCH_J : Z := (symaddr (Symbols.Ubsan.s_inflate + 0x2204)%Z).   (* [comment removed for export] *)
Definition PC_MATCH_T : Z := (symaddr (Symbols.Ubsan.s_inflate + 0x222c)%Z).   (* [comment removed for export] *)

Definition mt_s1 (s : inflate_state) : inflate_state := iset_length s (is_length s - 1).
Definition mt_c1 (s : inflate_state) (c : icall) : icall := icset_outbuf c (arr_set (ic_outbuf c) 0 (arr_get (is_window s) (mt_idx s))).
Definition mt_r1 (r : iregs) : iregs := irset_put (irset_left r 0) 1.

(* [comment removed for export] *)
Lemma mt_len_K : forall len, 1 <= len < 2^32 ->
  (bv_unsigned (sx32 (wz (bv_swrap 32 (Z.land (bv_swrap 32 len) 18446744073709551615 - 1)))) = 0 <-> len - 1 = 0).
Proof.
  intros len R. rewrite bv_swrap32_sub_land, sx32_wz_u. pose proof (bv_swrap32_range (len-1)) as R1.
  rewrite (bv_swrap32_id (bv_swrap 32 (len-1))) by lia. rewrite <- (bv_swrap32_zero_iff (len - 1)) by lia.
  rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. split; intros H; [|rewrite H; reflexivity].
  set (y := bv_swrap 32 (len - 1)) in *. lia.
Qed.

Lemma land_sw_le : forall x y, 0 <= x < 2^32 -> 0 <= y < 2^31 ->
  (Z.land (bv_swrap 32 x) 18446744073709551615 <= y <-> x <= y).
Proof.
  intros x y Hx Hy. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 32) with 4294967296. change (4294967296 / 2) with 2147483648.
  change (2 ^ 64) with 18446744073709551616. lia.
Qed.

Ltac zto t := repeat (lazymatch goal with |- evt _ _ (MS _ _ (wz ?p) _ _ _ _) => assert_fails (constr_eq p t); zs end).
Lemma match_tail_wb : forall X s c r q ms,
  ILOOPh X (mkW s c r) PC_MATCH_T q ms ->
  h9 q = wz (il_NO (ix_L X) + ir_put r) -> h10 q = wz (-2) -> h18 q = wz (ir_bits r) -> h22 q = wz (ir_hold r) ->
  h24 q = wz (ir_have r) -> h25 q = wz (il_NI (ix_L X) + ir_next r) ->
  h11 q = wz (il_Aw (ix_L X) + mt_idx s) -> h12 q = wz 1 -> h13 q = wz (bv_swrap 32 (is_length s)) -> h14 q = wz 1 ->
  ix_ok X -> ix_hasw X = true -> is_window_blk s <> None -> 0 <= mt_idx s < 32768 -> 0 <= arr_get (is_window s) (mt_idx s) < 256 ->
  ir_left r = 1 -> ir_put r = 0 -> arr_len (ic_outbuf c) = 1 -> length (ix_rest0 X) = 1%nat -> 1 <= is_length s < 2^32 -> 0 <= is_mode s < 2^31 -> is_wbits s = ix_wb X -> mt_idx s < 2 ^ ix_wb X ->
  evt usegs (IPOST X (if is_length s - 1 =? 0 then ARun tt (mkW (iset_mode (mt_s1 s) LEN) (mt_c1 s c) (mt_r1 r)) else ARun tt (mkW (mt_s1 s) (mt_c1 s c) (mt_r1 r)))) ms.
Proof.
  intros X s c r q ms HL H9 H10 H18 H22 H24 H25 H11 H12 H13 H14 XO HASW NWB RIDX RBYTE HL1 HP0 HOB HR0 RLEN RMODE HWBX RIDXW0.
  destruct q as [h5 h6 h7 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h28 h29 h30 h31]; hred_in H9; hred_in H10; hred_in H11; hred_in H12; hred_in H13; hred_in H14; hred_in H18; hred_in H22; hred_in H24; hred_in H25; subst h9 h10 h11 h12 h13 h14 h18 h22 h24 h25.
  iarm_openh HL. ix_open XO.
  pose proof (xo_win _ XO HASW) as XWin.
  pose proof (iout_bytes_length (ix_rest0 X) c (ir_put r) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  pose proof (av8_zlength (ix_input X) (arr_len (ix_input X)) ltac:(lia)) as LIN.
  open_IST ST. open_isA GA.
  unfold iwin in Gwin. destruct (is_window_blk s) as [wb|] eqn:EWB; [|contradiction]. clear NWB.
  pose proof (iwsz_wb s X HWBX) as EWZ.
  pose proof (munch_refl (ix_Wf X) m) as MUf; unfold ix_Wf in MUf; pose proof (wmono_refl usegs m) as WMf.
  unfold PC_MATCH_T. rewrite EWZ in Gwin.
  assert (AWL : arr_len (is_window s) = 2 ^ ix_wb X) by (destruct ARRS as (_&_&_&AW); rewrite <- EWZ; apply AW; rewrite EWB; discriminate).
  pose proof (av8_zlength (is_window s) (2 ^ ix_wb X) ltac:(lia)) as LWIN.
  do 9 zs. br_false. do 2 zs. br_false.
  ld8 Gwin (is_window s) (2 ^ ix_wb X) (il_Aw (ix_L X)) (mt_idx s) ltac:(exact RBYTE).
  zs. zs.
  pose proof (u8arr_store_ok usegs _ _ _ (ir_put r) (wa (il_NO (ix_L X) + ir_put r)) OUT ltac:(lia) eq_refl) as SOK.
  zs. zs. rewrite le1_wz_byte by exact RBYTE.
  pose proof (u8arr_write usegs _ _ _ (ir_put r) (Z_to_bv 8 (arr_get (is_window s) (mt_idx s))) OUT ltac:(lia)) as OUT2. clear OUT LOB.
  store_done.
  rewrite iout_bytes_store in OUT2 by lia.
  pose proof (iout_bytes_length (ix_rest0 X) (icset_outbuf c (arr_set (ic_outbuf c) (ir_put r) (arr_get (is_window s) (mt_idx s)))) (ir_put r + 1) ltac:(lia)) as LOB.
  apply (f_equal Z.of_nat) in LOB.
  zs. zs. br_false. do 4 zs. zs. br_cases K.
  - apply (proj1 (mt_len_K (is_length s) RLEN)) in K. replace (is_length s - 1 =? 0) with true by (symmetry; apply Z.eqb_eq; exact K).
    do 4 zs. itr_groups MUf WMf.
      apply evt_done. cbn [IPOST]. eexists _, _. eapply ILOOP_intro; unfold mt_s1, mt_c1, mt_r1; ired; [ireg .. |].
      rewrite HP0 in OUT2; change (0 + 1) with 1 in OUT2.
      apply IMEM_intro; inorm;
      [ exists j0, jf; exact FRM | exact STK | exact ZS
      | constructor; inorm; [unfold isA, isA_cells; inorm; rewrite EWB; close_cells GA; rewrite ?bv_swrap32_sub_land; apply le4_swrap32| exact GT| exact Gl| exact Gw| exact Gc| unfold iwin; inorm; rewrite EWB; unfold iwsz; inorm; rewrite HWBX; exact Gwin| exact ARRS| unfold ilay_ok in *; inorm; exact LAY]
      | exact IN | unfold iout; exact OUT2 | eassumption | exact MU | exact WM ].
  - assert (K' : is_length s - 1 <> 0) by (intros E; apply K; apply (proj2 (mt_len_K (is_length s) RLEN)); exact E).
    replace (is_length s - 1 =? 0) with false by (symmetry; apply Z.eqb_neq; exact K').
    do 1 zs. itr_groups MUf WMf.
      apply evt_done. cbn [IPOST]. eexists _, _. eapply ILOOP_intro; unfold mt_s1, mt_c1, mt_r1; ired; [ireg .. |].
      rewrite HP0 in OUT2; change (0 + 1) with 1 in OUT2.
      apply IMEM_intro; inorm;
      [ exists j0, jf; exact FRM | exact STK | exact ZS
      | constructor; inorm; [unfold isA, isA_cells; inorm; rewrite EWB; close_cells GA; rewrite ?bv_swrap32_sub_land; apply le4_swrap32| exact GT| exact Gl| exact Gw| exact Gc| unfold iwin; inorm; rewrite EWB; unfold iwsz; inorm; rewrite HWBX; exact Gwin| exact ARRS| unfold ilay_ok in *; inorm; exact LAY]
      | exact IN | unfold iout; exact OUT2 | eassumption | exact MU | exact WM ].
Qed.


(* [N4->U] stubbed with W5V statement.         (U,                  ,                W012: unprovable with W5V's fixed
   window, the window load may then read the stack cell stored at        ): W5N's [N4] window premises, the index
   below the state's own window size (iwsz s) and is_wbits s = ix_wb X *)
(* [W14-CONFLICT] both W5W and route Z changed this block; W5W text kept *)
Lemma match_tail : forall X s c r q ms,
  ILOOPh X (mkW s c r) PC_MATCH_T q ms ->
  h9 q = wz (il_NO (ix_L X) + ir_put r) -> h10 q = wz (-2) -> h18 q = wz (ir_bits r) -> h22 q = wz (ir_hold r) ->
  h24 q = wz (ir_have r) -> h25 q = wz (il_NI (ix_L X) + ir_next r) ->
  h11 q = wz (il_Aw (ix_L X) + mt_idx s) -> h12 q = wz 1 -> h13 q = wz (bv_swrap 32 (is_length s)) -> h14 q = wz 1 ->
  ix_ok X -> ix_hasw X = true -> is_window_blk s <> None -> 0 <= mt_idx s < (iwsz s) -> 0 <= arr_get (is_window s) (mt_idx s) < 256 ->
  ir_left r = 1 -> ir_put r = 0 -> arr_len (ic_outbuf c) = 1 -> length (ix_rest0 X) = 1%nat -> 1 <= is_length s < 2^32 -> 0 <= is_mode s < 2^31 ->
  is_wbits s = ix_wb X ->   (* [N4] *)
  evt usegs (IPOST X (if is_length s - 1 =? 0 then ARun tt (mkW (iset_mode (mt_s1 s) LEN) (mt_c1 s c) (mt_r1 r)) else ARun tt (mkW (mt_s1 s) (mt_c1 s c) (mt_r1 r)))) ms.
Proof.
  (*                     from match_tail_wb (the      rung's proof): iwsz s = 2 ^ ix_wb X by iwsz_wb, and
     ix_wb X <= 15 (xo_wb) gives the old 32768 bound *)
  intros X s c r q ms HL H9 H10 H18 H22 H24 H25 H11 H12 H13 H14 XO HASW NWB RIDX RBYTE HL1 HP0 HOB HR0 RLEN RMODE HWBX.
  pose proof (iwsz_wb s X HWBX) as EWZ.
  pose proof (xo_wb _ XO) as XWB.
  rewrite EWZ in RIDX.
  assert (RIDX' : 0 <= mt_idx s < 32768).
  { split; [lia|]. eapply Z.lt_le_trans; [exact (proj2 RIDX)|]. change 32768 with (2 ^ 15). apply Z.pow_le_mono_r; lia. }
  exact (match_tail_wb X s c r q ms HL H9 H10 H18 H22 H24 H25 H11 H12 H13 H14 XO HASW NWB RIDX' RBYTE HL1 HP0 HOB HR0
           RLEN RMODE HWBX (proj2 RIDX)).
Qed.
Local Ltac fin_cut HMEM EIDX :=
  apply evt_done; eexists; split; [eapply ILOOPh_intro; ired; [ireg .. | exact HMEM]|];
  cbn [h9 h10 h11 h12 h13 h14 h18 h22 h24 h25]; rewrite EIDX; rewrite ?land_u32_small by lia; repeat split; ireg.
(* [comment removed for export] *)
Local Ltac clamps HMEM EIDX ESL sl s :=
  let K5 := fresh "K5" in
  do 3 zs; gX; zs; rewrite ESL; zstep; br_cases K5;
  [ (* [comment removed for export] *) zs; gF; zs; fin_cut HMEM EIDX
  | (* [comment removed for export] *)
    let Esl := fresh "Esl" in let B1 := fresh "B" in let B2 := fresh "B" in
    let K6 := fresh "K6" in
    assert (B1 : 0 <= is_length s < 2^32) by lia; pose proof K5 as K6; unfold sl in K6;
    lazymatch type of K6 with _ <= ?y => assert (B2 : 0 <= y < 2^31) by lia end;
    apply (proj1 (sx32u_le_small (is_length s) _ B1 B2)) in K6;
    assert (Esl : sl = is_length s) by (unfold sl; apply bv_swrap32_id; lia);
    zs; rewrite Esl; zs; gF; zs; rewrite <- Esl; fin_cut HMEM EIDX ].

Lemma match_core : forall X w x26 x12 ms,
  ILOOP X w PC_MATCH x26 x12 ms -> ix_ok X -> WINV w -> PATI X w -> is_mode (w_s w) = MATCH ->
  evt usegs (fun ms' => IPOST X (arm_MATCH ivar_ref w) ms' /\ PATI X (wof (arm_MATCH ivar_ref w))) ms.
Proof.
  intros X [s c r] x26 x12 ms HL XO HW HP HM.
  apply ILOOPh_of_ILOOP in HL. destruct HL as (q & HL & E26 & E12 & HH). cbn [w_s w_c w_r] in *.
  destruct q as [g5 g6 g7 g9 g10 g11 g12 g13 g14 g15 g16 g17 g18 g19 g20 g21 g22 g23 g24 g25 g26 g28 g29 g30 g31].
  unfold hhome in HH. hred_in HH. hred_in E26. hred_in E12. destruct HH as (E9 & E10 & E11 & E13 & E18 & E22 & E24 & E25).
  subst g9 g10 g11 g13 g18 g22 g24 g25 g26 g12.
  destruct HW as (HCORE & HREGS & HMF & HWF & HWB). cbn [w_s w_c w_r] in *.
  destruct HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  pose proof HP as (Pw & Pwb & Phd & Pfl & Pgz & Pwin & Pin & Pin1 & Pout & Pout1 & Pisr & (POB & POW & POL & PNP & PHW) & PBK). cbn [w_s w_c w_r] in *.
  rewrite HM in HMF. unfold MF in HMF. cbn in HMF. destruct HMF as (_ & _ & _ & Hlen1 & Hoff).
  destruct (match_win_facts s HCORE ltac:(rewrite Pwb; exact (xo_wb _ XO))) as (Hws & Hwh & Hwn & HWIN). apply (id : _ -> hide _) in HWIN. pose proof (iwsz_range s ltac:(rewrite Pwb; exact (xo_wb _ XO))) as HWR.
  assert (Csane : is_sane s = 1) by (destruct HCORE as (_&_&_&_&_&_&_&_&_&_&_&_&H&_); exact H).
  assert (Clen : 0 <= is_length s < 2^32) by (destruct HCORE as (_&_&_&_&_&_&_&_&_&_&_&_&_&H); exact H).
  assert (Pf0 : is_flags s = 0) by (destruct Pfl as [Pf|(Pf & [E|E] & _)]; [exact Pf| |]; rewrite HM in E; discriminate E).
  assert (RMODE : 0 <= is_mode s < 2^31) by (rewrite HM; unfold MATCH; lia).
  apply (id : _ -> hide _) in Pisr. apply (id : _ -> hide _) in Pwin. apply (id : _ -> hide _) in POW. apply (id : _ -> hide _) in PBK.
  clear HCORE HWF HWB Pfl Pgz PNP RH Rin PHW.
  iarm_openh_keep HL HMEM.
  ix_open XO. unfold PC_MATCH.
  pose proof (av8_zlength (ix_input X) (arr_len (ix_input X)) ltac:(lia)) as LIN.
  pose proof (iout_bytes_length (ix_rest0 X) c (ir_put r) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  open_IST ST. open_isA GA. open_izs ZS. ifineS m.
  unfold hide in Pwin. assert (PwbW : is_window_blk s <> None -> is_wbits s = ix_wb X) by (intros; exact Pwb).
  zs. zs. br_cases K.
  - assert (Kl : ir_left r = 0) by lia.
    rewrite (arm_MATCH_eq s c r Csane). replace (ir_left r =? 0) with true by (symmetry; apply Z.eqb_eq; exact Kl).
    zto (symaddr (Symbols.Ubsan.s_inflate + 0x25f8)%Z). itr_groups MUf WMf.
    apply evt_done. split; [|exact HP].
    cbn [IPOST]. eapply ILEAVE_intro; ired; [ireg .. |].
    apply IMEML_intro; inorm;
    [ unfold iframeL, iframe_cells; rewrite Kl; eexists _, _, _; exact FRM | exact STK
    | eexists _, _, _, _, _; unfold izs_call_cells, izs_priv_cells, Z_ZCALLOC, Z_ZCFREE; cbn [app]; inorm; close_cells ZS
    | constructor; inorm; [unfold isA, isA_cells; inorm; close_cells GA| exact GT| exact Gl| exact Gw| exact Gc| exact Gwin| exact ARRS| exact LAY]
    | exact IN | unfold iout; exact OUT | eassumption | exact MU | exact WM ].
  - assert (HL1 : ir_left r = 1) by lia. assert (HP0 : ir_put r = 0) by lia. assert (HO1 : ir_out r = 1) by lia.
    rewrite (arm_MATCH_pat s c r Csane HL1 HO1 HP0) by lia.
    do 4 zs. zs. br_cases K2.
    { exfalso. rewrite Z.add_0_r in K2. pose proof (bv_swrap32_range (is_offset s)) as RO.
      assert (L0 : Z.land (bv_swrap 32 (is_offset s)) 18446744073709551615 = 0).
      { revert K2. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
        pose proof (Z.mod_pos_bound (bv_swrap 32 (is_offset s)) (2^64) ltac:(lia)). lia. }
      apply (proj1 (land64_zero_iff (bv_swrap 32 (is_offset s)) ltac:(lia))) in L0. apply (proj1 (bv_swrap32_zero_iff (is_offset s) ltac:(lia))) in L0. lia. }
    clear K2. do 2 zs. zs. br_cases K3.
    2:{ replace (ir_out r - ir_left r) with 0 in K3 by lia. rewrite Z.sub_0_r in K3.
        assert (Kf : is_whave s < is_offset s) by (apply Z.nle_gt; intros C; apply (proj2 (Z.nle_gt _ _) K3); apply (proj2 (land_sw_le (is_offset s) (is_whave s) ltac:(lia) ltac:(lia))); exact C).
        replace (is_whave s <? is_offset s) with true by (symmetry; apply Z.ltb_lt; exact Kf).
        open_isT GT. do 2 zs. rewrite Csane. zs. br_false.
        zto (symaddr (Symbols.Ubsan.s_inflate + 0x170)%Z).
        itr_groups MUf WMf.
        apply evt_done. split.
        - cbn [IPOST]. eexists _, _. eapply ILOOP_intro; ired; [ireg .. |].
          apply IMEM_intro; inorm;
          [ exists j0, jf; exact FRM | exact STK
          | eexists _, _, _, _, _; unfold izs_call_cells, izs_priv_cells, Z_ZCALLOC, Z_ZCFREE; cbn [app]; inorm; close_cells ZS
          | constructor; inorm; [unfold isA, isA_cells; inorm; close_cells GA| unfold isT, isT_cells; exists padT; inorm; close_cells GT| exact Gl| exact Gw| exact Gc| exact Gwin| exact ARRS| exact LAY]
          | exact IN | unfold iout; exact OUT | eassumption | exact MU | exact WM ].
        - cbn [wof]. unfold hide in Pisr, PBK. eapply PATI_step; [exact HP| reflexivity| reflexivity| reflexivity| exact Pf0| unfold BAD, FLAGS, HCRC; cbn; lia| reflexivity..| exact Pisr | bk_keep]. }
    replace (ir_out r - ir_left r) with 0 in * by lia. rewrite Z.sub_0_r in *.
    apply (proj1 (land_sw_le (is_offset s) (is_whave s) ltac:(lia) ltac:(lia))) in K3. rename K3 into Kok.
    replace (is_whave s <? is_offset s) with false by (symmetry; apply Z.ltb_ge; exact Kok).
    unfold hide in HWIN. destruct (HWIN ltac:(lia)) as (EWS & NWB & RIDX & WN).
    assert (HASW : ix_hasw X = true) by (apply Pwin; exact NWB).
    assert (RBYTE : 0 <= arr_get (is_window s) (mt_idx s) < 256).
    { unfold hide in POW. apply POW. destruct ARRS as (_ & _ & _ & AW). rewrite (AW NWB). exact RIDX. }
    assert (EWA : win_addr (ix_L X) (is_window_blk s) = il_Aw (ix_L X)) by (destruct (is_window_blk s); [reflexivity| contradiction]).
    rewrite EWA in GA. pose proof (xo_win _ XO HASW) as XWin.
    pose proof (iwsz_wb s X Pwb) as EWZ.
    pose proof (bv_swrap32_range (is_length s)) as RSL. pose proof (sx32_wz_u (is_length s)) as ESL.
    set (sl := bv_swrap 32 (is_length s)) in *.
    eapply (evt_cut usegs (fun ms1 => exists q, ILOOPh X (mkW s c r) PC_MATCH_T q ms1 /\ h9 q = wz (il_NO (ix_L X) + ir_put r) /\ h10 q = wz (-2)
                /\ h18 q = wz (ir_bits r) /\ h22 q = wz (ir_hold r) /\ h24 q = wz (ir_have r) /\ h25 q = wz (il_NI (ix_L X) + ir_next r)
                /\ h11 q = wz (il_Aw (ix_L X) + mt_idx s) /\ h12 q = wz 1 /\ h13 q = wz sl /\ h14 q = wz 1)).
    { zs. zs. br_cases K4.
      - assert (EIDX : mt_idx s = is_wnext s - is_offset s) by (unfold mt_idx; replace (is_wnext s <? is_offset s) with false by (symmetry; apply Z.ltb_ge; lia); reflexivity).
        do 5 zs. rewrite land_u32_small by lia. gF. clamps HMEM EIDX ESL sl s.
      - assert (EIDX : mt_idx s = is_wsize s - (is_offset s - is_wnext s)) by (unfold mt_idx; replace (is_wnext s <? is_offset s) with true by (symmetry; apply Z.ltb_lt; lia); reflexivity).
        do 7 zs. rewrite ?land_u32_small by lia. gT. clamps HMEM EIDX ESL sl s. }
    intros ms1 (q & HJ & E9 & E10 & E18 & E22 & E24 & E25 & E11 & E12 & E13 & E14).
    eapply evt_mono; [exact (match_tail_wb X s c r q ms1 HJ E9 E10 E18 E22 E24 E25 E11 E12 E13 E14 XO HASW NWB ltac:(lia) RBYTE HL1 HP0 ltac:(lia) ltac:(lia) ltac:(lia) RMODE Pwb ltac:(lia))|].
    intros ms' HPO. split; [exact HPO|]. unfold hide in Pisr, PBK.
    destruct (is_length s - 1 =? 0); cbn [wof];
      (eapply (PATI_step_put X s c r _ _ _ (arr_get (is_window s) (mt_idx s)));
       [exact HP| reflexivity| reflexivity| reflexivity| exact Pf0| ired; rewrite ?HM; unfold LEN, MATCH, FLAGS, HCRC; lia| reflexivity| reflexivity
       | ired; rewrite HP0; reflexivity| exact RBYTE| lia| ired; lia| reflexivity| ired; lia| ired; rewrite ?HM; reflexivity| exact Pisr| bk_keep]).
Qed.
