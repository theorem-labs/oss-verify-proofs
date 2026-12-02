(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the release binaries of zlib/example_dict_fuzzer; module paths for zlib/example_dict_fuzzer. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Tac ImageA RzCPS NodesA SysStep Bytes Arr.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Z_kit Z_dview Z_drep Z_irep Z_ikit Z_infl_pure Z_infl_pure2.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Z_infl_defs Z_infl_defs2 Z_infl_c_pure.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZProg ZIface ZChecksum AdlerModel DeflateLz InflateState InflateArms Inflate RefInflateSafeD RefInflateSafeTY RefInflateArmLib RefInflateSafeH RefInflateA_TYPE RefInflateA_STORED RefInflateA_COPY.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout R_cache_defs R_isPoisoned RT_iface D_defs D_kit I_lift I_lkit X_atexit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import ZG_dview ZG_drep ZG_dkit ZG_irep.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Z_bkit ZA_kit Z_dimgA Z_iimgA Z_zriA Z_infl_defsA Z_infl_c_kitA Z_infl_a_checkA Z_infl_a_copydefA.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Z_infl_fastA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.
Local Ltac transport_chunks_extra m a bs n Hn Ha Hl ::= zsh_transport_store m a bs n Hn Ha Hl.
Local Ltac transport_call_extra segs W m m' MU WM ::= zsh_transport_call segs W m m' MU WM.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shz ].
Local Ltac OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.Lib.Step.slia ::= islia.
Local Notation wz := (Z_to_bv 64).
Import Z_infl_c_pure.

Local Ltac lia ::= gi_lia_tuned.
Local Ltac OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.B.Z_infl_defsA.islia ::= gi_islia.
Local Ltac OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.B.Z_infl_defsA.isep_with XO f ::= gi_isep_with XO f.
Local Ltac OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.B.Z_infl_defsA.isep_win XO f ::= gi_isep_win XO f.
Local Ltac OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.A.ZG_dkit.cell_eq ::= gi_cell_eq.
Local Ltac OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.B.Z_infl_c_kitA.ma_close_common RT AF X Σ m m1 MU WM XO HS HA il ft ::= ma_close_commonF RT AF X Σ m m1 MU WM XO HS HA il ft.
Local Ltac OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.B.Z_infl_a_checkA.ck_close_common RT AF X Σ m m1 MU WM XO HS HA il ft ::= ck_close_commonF RT AF X Σ m m1 MU WM XO HS HA il ft.
Definition PC_STORED_J : Z := 0x9fde0.
Definition PC_STORED_P : Z := 0x9f8f8.

Section A_STORED.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

Local Notation copy_coreA := (Z_infl_a_copydefA.copy_coreA RT).

Lemma arm_COPY__eqA : forall s c r, arm_COPY_ (mkW s c r) = arm_COPY (mkW (iset_mode s COPY) c r).
Proof. intros s c r. unfold arm_COPY_. rewrite abind_run, set_mode_eq. reflexivity. Qed.

Lemma copyA__pre : forall X s c r Σ q ms,
  ILOOPh RT X (mkW s c r) Σ PC_COPY_ q ms -> hhome X r q ->
  ix_ok X -> IΣ RT X Σ -> REGS c r -> PATI X (mkW s c r) ->
  evt bsegs (fun ms' => exists q', ILOOPh RT X (mkW (iset_mode s COPY) c r) Σ PC_COPY q' ms' /\ hhome X r q') ms.
Proof.
  intros X s c r Σ [x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x25 x26 x28 x29 x30 x31 F fc] ms HL HQ XO HS HREGS HP.
  destruct HL as (m & -> & HMEM & HA).
  unfold hhome in HQ. hred_in HQ. destruct HQ as (E1 & E15 & E5 & E17 & E23). subst. hred.
  pose proof HMEM as ((j0 & j8 & j16 & j232 & j320 & j544 & j552 & FRM) & SAV & FAK & STK & [ZS ST] & ZSH & IN & OUT & MI & CPA & WM0).
  unfold iframe_cells, islots in FRM. cbv zeta in FRM. unfold iout in OUT. cbn [w_s w_c w_r] in *.
  pose proof HP as (Pw & Pwb & _ & _ & _ & Pwin & Pin & Pin1 & Pout & Pout1 & _). cbn [w_s w_c w_r ixP Z_infl_defs.ix_L Z_infl_defs.ix_input Z_infl_defs.ix_rest0 Z_infl_defs.ix_hasw] in Pw, Pwb, Pwin, Pin, Pin1, Pout, Pout1.
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & _ & Rli & Rlo).
  apply (id : _ -> hide _) in RH.
  ix_openk XO. pose proof HS as (LV & FRS & SP0).
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  assert (IN' : In (il_As (ix_L X), 7176) (rt_live RT Σ)) by (rewrite LV; exact (proj2 (proj2 (proj2 XAs)))).
  pose proof (Z_infl_defs.iout_bytes_length (ix_rest0 X) c (ir_put r) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (munch_refl (ix_Wf X) m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (AM : forall m', munch (ix_Wf X) m m' -> wmono bsegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' (ix_Wf X) (ix_lo X) HA); [rewrite SP0; lia| exact MU'| exact WM'| exact (wclient_Wf RT X Σ XO HS)]. }
  unfold ix_Wf in MU, AM.
  destruct ST as [GA GT Gl Gw Gc GW ARR LAY]. unfold isA, isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  zhide.
  unfold PC_COPY_.

  zs. zs. zs. if_true. zs. zs.
  pose proof (xo_os _ XO) as XOS. pose proof (xo_is _ XO) as XIS. unfold apart in XOS, XIS. ix_sepS XO. zs. clear XOS XIS XSEP.
  unfold hide in RH.
  apply evt_done. eexists. split.
  { eapply ILOOPh_intro; try reflexivity; [| exact (AM _ MU WM)]. unfold COPY. gi_close_pre0 RT AF m. gi_itr2. gi_itr2. gi_itr2. gi_itr2. gi_itr_rest. gi_s_intro IMEM_intro. gi_s_frame_imem. gi_s_saved. gi_s_fake. eassumption. gi_s_zs_ck.
    gi_s_ist. gi_s_isA_ck. gi_s_isT. assumption. assumption. assumption. gi_s_iwin. assumption. gi_s_ilay.
    assumption. assumption. gi_s_out. assumption. gi_s_cp. assumption. Unshelve. }
  unfold hhome; hred; repeat split; reflexivity.
Qed.

Lemma land24 : forall b, 0 <= b < 32 -> Z.land b 24 = b - Z.land b 7.
Proof.
  intros b Hb. destruct b as [|p|p]; [reflexivity| |lia].
  do 5 (destruct p as [p|p|]; try lia; try reflexivity).
Qed.
Lemma lxor_swap_eq : forall a b m, Z.lxor b a = m <-> a = Z.lxor b m.
Proof.
  intros a b m. split; intros H.
  - rewrite <- H. rewrite <- Z.lxor_assoc, Z.lxor_nilpotent, Z.lxor_0_l. reflexivity.
  - rewrite H. rewrite <- Z.lxor_assoc, Z.lxor_nilpotent, Z.lxor_0_l. reflexivity.
Qed.
Lemma lxor_lt_pow2 : forall a b n, 0 <= a < 2 ^ n -> 0 <= b < 2 ^ n -> 0 <= n -> 0 <= Z.lxor a b < 2 ^ n.
Proof.
  intros a b n Ha Hb Hn. assert (NN : 0 <= Z.lxor a b) by (apply Z.lxor_nonneg; lia). split; [exact NN|].
  destruct (Z.eq_dec (Z.lxor a b) 0) as [E|NZ]; [rewrite E; apply Z.pow_pos_nonneg; lia|].
  assert (LA : Z.log2 a < n). { destruct (Z.eq_dec a 0) as [->|Na]; [|apply Z.log2_lt_pow2; lia]. cbn. destruct (Z.eq_dec n 0) as [->|]; [|lia]. exfalso. change (2 ^ 0) with 1 in *. assert (b = 0) by lia. subst. apply NZ. reflexivity. }
  assert (LB : Z.log2 b < n). { destruct (Z.eq_dec b 0) as [->|Nb]; [|apply Z.log2_lt_pow2; lia]. cbn. destruct (Z.eq_dec n 0) as [->|]; [|lia]. exfalso. change (2 ^ 0) with 1 in *. assert (a = 0) by lia. subst. apply NZ. reflexivity. }
  apply Z.log2_lt_pow2; [lia|]. eapply Z.le_lt_trans; [apply Z.log2_lxor; lia|]. apply Z.max_lub_lt; assumption.
Qed.

Definition PC_STORED_NB : Z := 0x9f8cc.

Definition STN (X : ictx) (r1 : iregs) (q : iscrh) : Prop :=
  h11 q = wz (il_NI (ix_L X) + ir_next r1) /\ h16 q = wz (il_NI (ix_L X) + ir_next r1)
  /\ h17 q = wz (ir_bits r1) /\ h7 q = wz (ir_bits r1) /\ h14 q = wz (ir_bits r1)
  /\ h12 q = wz (ir_have r1) /\ h10 q = wz (ir_have r1) /\ h23 q = wz (ir_hold r1) /\ h1 q = wz (ix_Fr X).

Definition STQ (X : ictx) (r1 : iregs) (q : iscrh) : Prop :=
  h13 q = wz (il_NI (ix_L X) + ir_next r1) /\ h12 q = wz (ir_have r1) /\ h7 q = wz (ir_bits r1) /\ h23 q = wz (ir_hold r1) /\ h1 q = wz (ix_Fr X).

Lemma storedA_bb : forall X s c r Σ x11 x12 ms,
  arm_entry RT X (mkW s c r) Σ PC_STORED x11 x12 ms ->
  ix_ok X -> IΣ RT X Σ -> REGS c r ->
  evt bsegs (fun ms' => exists q',
        (ir_bits (bb_r r) <= 31 /\ ILOOPh RT X (mkW s c (bb_r r)) Σ PC_STORED_NB q' ms' /\ STN X (bb_r r) q')
     \/ (32 <= ir_bits (bb_r r) /\ ILOOPk RT X (mkW s c (bb_r r)) Σ PC_STORED_J q' ms' /\ STQ X (bb_r r) q')) ms.
Proof.
  intros X s c r Σ x11 x12 ms HL XO HS HREGS.
  unfold arm_entry in HL. destruct HL as (x6 & x7 & x13 & x14 & x16 & x19 & x20 & x25 & x22 & x28 & x30 & x31 & F & fc & m & -> & HMEM & HA). cbn [w_s w_c w_r] in *.
  pose proof HMEM as ((j0 & j8 & j16 & j232 & j320 & j544 & j552 & FRM) & _).
  unfold iframe_cells, islots in FRM. cbv zeta in FRM.
  destruct HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  assert (RH64 : 0 <= ir_hold r < 2^64).
  { split; [lia|]. eapply Z.lt_le_trans; [exact (proj2 RH)|]. apply Z.pow_le_mono_r; lia. }
  destruct (bb_r_facts r ltac:(lia) RH) as (B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9 & B10 & B11).
  pose proof (land7_le (ir_bits r) ltac:(lia)) as R7.
  assert (HMI : IMEM X (mkW s c (bb_r r)) m) by (eapply IMEM_regs; [exact HMEM| assumption..]).
  assert (HMK : IMEMK X (mkW s c (bb_r r)) m) by (exact (IMEMK_of_IMEM _ _ _ HMI)).
  apply (id : _ -> hide _) in RH. clear B11.
  ix_openk XO.
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  zhide.
  unfold PC_STORED. zs. zs. zs. rewrite (land63_small (Z.land (ir_bits r) 7)) by lia. zs. br_cases K.
  -
    zs. rewrite land_m8_u64 by lia. zs. zs.
    apply evt_done. eexists. right. split; [rewrite B10; lia|]. split.
    { eapply ILOOPk_intro; try reflexivity; [exact HMK| exact HA]. }
    unfold STQ. hred. rewrite B1, B2, B8, B9. repeat split; reflexivity.
  -
    zs. rewrite land24 by lia. zs. zs. zs. zs. zs. zs.
    apply evt_done. eexists. left. split; [rewrite B10; lia|]. split.
    { eapply ILOOPh_intro; try reflexivity; [exact HMI| exact HA]. }
    unfold STN. hred. rewrite B1, B2, B8, B9. repeat split; reflexivity.
Qed.

Lemma storedA_tail_bad : forall X s c r Σ q ms,
  ILOOPk RT X (mkW s c r) Σ PC_STORED_J q ms -> STQ X r q ->
  ix_ok X -> IΣ RT X Σ -> REGS c r -> PATI X (mkW s c r) ->
  Z.land (ir_hold r) 65535 <> Z.lxor (Z.shiftr (ir_hold r) 16) 65535 ->
  evt bsegs (IPOST RT X Σ (ARun tt (mkW (iset_mode s BAD) (icset_msg c MSG_invalid_stored_block_lengths) r))) ms.
Proof.
  intros X s c r Σ [x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x25 x26 x28 x29 x30 x31 F fc] ms HL HQ XO HS HREGS HP NEQ.
  destruct HL as (m & -> & HMEM & HA).
  unfold STQ in HQ. hred_in HQ. destruct HQ as (E13 & E12 & E7 & E23 & E1). subst. hred.
  pose proof HMEM as ((r0 & j0 & j8 & j16 & j232 & j320 & j544 & j552 & (Fin & Fout & Fput & Fret & Fleft) & FRM) & SAV & FAK & STK & [ZS ST] & ZSH & IN & OUT & MI & CPA & WM0).
  unfold iframe_cells, islots in FRM. cbv zeta in FRM. rewrite Fin, Fout, Fput, Fret, Fleft in FRM. unfold iout in OUT. cbn [w_s w_c w_r] in *.
  pose proof HP as (Pw & Pwb & _ & _ & _ & Pwin & Pin & Pin1 & Pout & Pout1 & _). cbn [w_s w_c w_r ixP Z_infl_defs.ix_L Z_infl_defs.ix_input Z_infl_defs.ix_rest0 Z_infl_defs.ix_hasw] in Pw, Pwb, Pwin, Pin, Pin1, Pout, Pout1.
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & _ & Rli & Rlo).
  assert (RH64 : 0 <= ir_hold r < 2^64).
  { split; [lia|]. eapply Z.lt_le_trans; [exact (proj2 RH)|]. apply Z.pow_le_mono_r; lia. }
  assert (RX : 0 <= Z.lxor (Z.shiftr (ir_hold r) 16) (Z.land (ir_hold r) 65535) < 2 ^ 64).
  { apply lxor_lt_pow2; [| |lia].
    - rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 16) with 65536. change (2 ^ 64) with 18446744073709551616 in *. Z.to_euclidean_division_equations. lia.
    - change 65535 with (Z.ones 16). rewrite Z.land_ones by lia. pose proof (Z.mod_pos_bound (ir_hold r) (2 ^ 16) ltac:(lia)) as Q. change (2 ^ 16) with 65536 in Q. change (2 ^ 64) with 18446744073709551616. lia. }
  apply (id : _ -> hide _) in RH.
  ix_openk XO. pose proof HS as (LV & FRS & SP0).
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  assert (IN' : In (il_As (ix_L X), 7176) (rt_live RT Σ)) by (rewrite LV; exact (proj2 (proj2 (proj2 XAs)))).
  pose proof (Z_infl_defs.iout_bytes_length (ix_rest0 X) c (ir_put r) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (munch_refl (ck_W X) m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (AM : forall m', munch (ck_W X) m m' -> wmono bsegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' (ck_W X) (ix_lo X) HA); [rewrite SP0; lia| exact MU'| exact WM'| exact (ck_W_client RT X Σ XO HS)]. }
  unfold ck_W in MU, AM.
  destruct ST as [GA GT Gl Gw Gc GW ARR LAY]. unfold isA, isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  destruct ZS as (p1 & p2 & dt & p3 & resv & ZS). unfold izs_call_cells, izs_priv_cells in ZS.
  cbn [app ii_zcalloc ii_zcfree haII Z_irep.il_As Z_irep.il_NI Z_irep.il_NO imsg_ptr] in ZS.
  zhide.
  unfold PC_STORED_J. zs. zs. zs. zs. zs. zs. zs. if_cases K; br_norm K; [|exfalso; apply NEQ; apply lxor_swap_eq; exact K]. clear K.

  zs. zs. zs. zs. zs. zs. if_true. zs. zs.
  pose proof (ix_strm_apart RT AF X Σ m XO HS HA) as [SEPNI SEPNO]. pose proof (xo_os _ XO) as XOS. pose proof (xo_is _ XO) as XIS. unfold apart in XOS, XIS. ix_sepS XO.
  zs. zs. zs. zs. zs. if_true. zs. zs. zs. zs. clear SEPNI SEPNO XOS XIS XSEP. zs.
  unfold hide in RH.
  apply evt_done. cbn [IPOST]. do 5 eexists. eapply ILOOP_intro; ired; try reflexivity.
  all: lazymatch goal with |- ART _ _ _ => exact (AM _ MU WM) | |- IMEM _ _ _ => idtac | |- _ => reflexivity end.
  unfold BAD. gi_close_pre0 RT AF m. gi_itr2. gi_itr2. gi_itr2. gi_itr2. gi_itr_rest. gi_s_intro IMEM_intro. gi_s_frame_imem. gi_s_saved. gi_s_fake. eassumption. gi_s_zs_ck.
    gi_s_ist. gi_s_isA_ck. gi_s_isT. assumption. assumption. assumption. gi_s_iwin. assumption. gi_s_ilay.
    assumption. assumption. gi_s_out. assumption. gi_s_cp. assumption. Unshelve.
Qed.

Lemma storedA_tail_ok : forall flush X s c r Σ q ms,
  ILOOPk RT X (mkW s c r) Σ PC_STORED_J q ms -> STQ X r q ->
  ix_ok X -> IΣ RT X Σ -> REGS c r -> PATI X (mkW s c r) -> ix_flush X = flush -> 0 <= flush <= 4 ->
  Z.land (ir_hold r) 65535 = Z.lxor (Z.shiftr (ir_hold r) 16) 65535 ->
  evt bsegs (fun ms' => exists q', ILOOPh RT X (mkW (iset_mode (iset_length s (Z.land (wrap32 (ir_hold r)) 65535)) COPY_) c (irset_bits (irset_hold r 0) 0)) Σ PC_COPY_ q' ms'
                         /\ hhome X (irset_bits (irset_hold r 0) 0) q') ms.
Proof.
  intros flush X s c r Σ [x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x25 x26 x28 x29 x30 x31 F fc] ms HL HQ XO HS HREGS HP EF RF EQ.
  destruct HL as (m & -> & HMEM & HA).
  unfold STQ in HQ. hred_in HQ. destruct HQ as (E13 & E12 & E7 & E23 & E1). subst. hred.
  pose proof HMEM as ((r0 & j0 & j8 & j16 & j232 & j320 & j544 & j552 & (Fin & Fout & Fput & Fret & Fleft) & FRM) & SAV & FAK & STK & [ZS ST] & ZSH & IN & OUT & MI & CPA & WM0).
  unfold iframe_cells, islots in FRM. cbv zeta in FRM. rewrite Fin, Fout, Fput, Fret, Fleft in FRM. unfold iout in OUT. cbn [w_s w_c w_r] in *.
  pose proof HP as (Pw & Pwb & _ & _ & _ & Pwin & Pin & Pin1 & Pout & Pout1 & _). cbn [w_s w_c w_r ixP Z_infl_defs.ix_L Z_infl_defs.ix_input Z_infl_defs.ix_rest0 Z_infl_defs.ix_hasw] in Pw, Pwb, Pwin, Pin, Pin1, Pout, Pout1.
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & _ & Rli & Rlo).
  assert (RH64 : 0 <= ir_hold r < 2^64).
  { split; [lia|]. eapply Z.lt_le_trans; [exact (proj2 RH)|]. apply Z.pow_le_mono_r; lia. }
  assert (RX : 0 <= Z.lxor (Z.shiftr (ir_hold r) 16) (Z.land (ir_hold r) 65535) < 2 ^ 64).
  { rewrite (proj2 (lxor_swap_eq _ _ 65535) EQ). lia. }
  assert (E16 : Z.land (ir_hold r) 65535 = Z.land (wrap32 (ir_hold r)) 65535).
  { rewrite land16_wrap32 by lia. change 65535 with (Z.ones 16). rewrite Z.land_ones by lia. reflexivity. }
  apply (id : _ -> hide _) in RH.
  ix_openk XO. pose proof HS as (LV & FRS & SP0).
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  assert (IN' : In (il_As (ix_L X), 7176) (rt_live RT Σ)) by (rewrite LV; exact (proj2 (proj2 (proj2 XAs)))).
  pose proof (Z_infl_defs.iout_bytes_length (ix_rest0 X) c (ir_put r) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (munch_refl (ix_Wf X) m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (AM : forall m', munch (ix_Wf X) m m' -> wmono bsegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' (ix_Wf X) (ix_lo X) HA); [rewrite SP0; lia| exact MU'| exact WM'| exact (wclient_Wf RT X Σ XO HS)]. }
  unfold ix_Wf in MU, AM.
  destruct ST as [GA GT Gl Gw Gc GW ARR LAY]. unfold isA, isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  zhide.
  unfold PC_STORED_J. zs. zs. zs. zs. zs. zs. zs. if_cases K; br_norm K; [exfalso; apply K; apply lxor_swap_eq; exact EQ|]. clear K.

  zs. zs. zs. zs. if_true. zs.
  pose proof (xo_os _ XO) as XOS. pose proof (xo_is _ XO) as XIS. unfold apart in XOS, XIS. ix_sepS XO.
  zs. zs. zs. zs. if_true. zs. zs. zs. zs. zs. zs. zs. zs. zs. clear XOS XIS XSEP. zs. zs. br_cases K; [clear K| exfalso; clear - K RF; lia].
  rewrite E16 in GA. unfold hide in RH.
  apply evt_done. eexists. split.
  { eapply ILOOPh_intro; try reflexivity; [| exact (AM _ MU WM)]. unfold COPY_. gi_close_pre0 RT AF m. gi_itr2. gi_itr2. gi_itr2. gi_itr2. gi_itr_rest. gi_s_intro IMEM_intro. gi_s_frame_imem. gi_s_saved. gi_s_fake. eassumption. gi_s_zs_ck.
    gi_s_ist. gi_s_isA_ck. gi_s_isT. assumption. assumption. assumption. gi_s_iwin. assumption. gi_s_ilay.
    assumption. assumption. gi_s_out. assumption. gi_s_cp. assumption. Unshelve. }
  unfold hhome; hred; ired; repeat split; reflexivity.
Qed.

Lemma za_same_refl0 : forall Σ, za_same RT Σ Σ 0.
Proof. intros Σ. unfold za_same. repeat split; try reflexivity. lia. Qed.

End A_STORED.
