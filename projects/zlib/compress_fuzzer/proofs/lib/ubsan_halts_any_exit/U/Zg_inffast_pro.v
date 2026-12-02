(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the binaries of zlib/compress_fuzzer. *)


From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.U Require Import Z_ikit Z_infl_defs Z_ukit Z_infl_pure Z_infl_c_pure Z_infl_c_tab Zg_infl_iface Zg_inffast_defs.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.Z Require Import ZProg ZIface InflateState InflateArms Inflate InflateFast InffastModel InffastCtx InffastSafe InffastMem.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit Require KReplay.
(* kr_t_Zg_inffast_pro: the encoded 1.3.1 proofs, dropped with them *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Definition ff_pro_post (X : ictx) (s : inflate_state) (c : icall) (r : iregs) (sv : ffsave) (m : mem) : machine_state -> Prop :=
  fun ms' => exists x1 x5 x6 x7 x13 x23 x27 x29 m',
    ms' = FFL X s c r (ff0_of s c) PC_FF_LOOP x1 x5 x6 x7 (wz 14) x13 x23 x27 x29 m'
    /\ munch [(ff_sp X, ff_sp X + 160)] m m' /\ wmono usegs m m' /\ mem_inv usegs m'
    /\ FFM X s c r sv (ff0_of s c) m'
    /\ iframe X r m' /\ stk usegs m' (ix_lo X) (ff_sp X) /\ ilens m' (ix_L X) s /\ iwork m' (ix_L X) s.

Lemma ff_bz_ne : forall a : Z, 0 <= a < 2^63 -> a <> 0 -> bv_eqb (Z_to_bv 64 a) (Z_to_bv 64 0) = false.
Proof.
  intros a Ha Hn. destruct (bv_eqb (Z_to_bv 64 a) (Z_to_bv 64 0)) eqn:E; [|reflexivity].
  exfalso. apply Fs.bv_eqb_eq in E. apply (f_equal bv_unsigned) in E. rewrite !unsigned_lit in E by lia. lia.
Qed.

Lemma ff_land7 : forall a : Z, a mod 8 = 0 -> Z.land a 7 = 0.
Proof.
  intros a H. change 7 with (Z.ones 3). rewrite Z.land_ones by lia.
  replace (2^3) with 8 by reflexivity. exact H.
Qed.

Lemma ff_ltu_false : forall A B : Z, 0 <= A -> 0 <= B -> A + B < 2^64 -> bv_ltu (Z_to_bv 64 (A + B)) (Z_to_bv 64 A) = false.
Proof.
  intros A B HA HB HL. unfold bv_ltu. rewrite (unsigned_lit (A + B)) by lia. rewrite (unsigned_lit A) by lia.
  apply Z.ltb_ge. lia.
Qed.

Lemma ff_land64 : forall a : Z, 0 <= a < 2^64 -> Z.land a 18446744073709551615 = a.
Proof.
  intros a H. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
  apply Z.mod_small. lia.
Qed.

Lemma ff_V : forall S : Z, Z.land (Z.land S 18446744073709551615) 4294967295 = wrap32 S.
Proof. intro S. unfold wrap32. rewrite <- Z.land_assoc. try (f_equal; reflexivity). Qed.

Lemma ff_ltu_false2 : forall A V : Z, 0 <= V -> V <= A -> A < 2^64 -> bv_ltu (Z_to_bv 64 A) (Z_to_bv 64 V) = false.
Proof.
  intros A V H1 H2 H3. unfold bv_ltu. rewrite (unsigned_lit A) by lia. rewrite (unsigned_lit V) by lia.
  apply Z.ltb_ge. lia.
Qed.

Lemma ff_lx0 : forall a b : Z, Z.lxor a b = 0 -> a = b.
Proof.
  intros a b H. apply Z.bits_inj'. intros n Hn.
  pose proof (f_equal (fun z => Z.testbit z n) H) as T. cbn beta in T. rewrite Z.lxor_spec, Z.bits_0 in T.
  destruct (Z.testbit a n) eqn:Ea, (Z.testbit b n) eqn:Eb; simpl in T; congruence.
Qed.

Lemma ff_prologue : forall (X : ictx) s c r (ra x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word) m,
  IMEM X (mkW s c r) m -> ix_ok X -> ff_restored s c r -> ff_typed X s c r ->
  evt usegs (ff_pro_post X s c r (mkFS ra x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27) m)
    (MS (mkR ra (wz (bv_unsigned (ix_sp X) + -256)) (ix_gp X) (ix_tp X) x5 x6 x7 x8 x9 (wz (il_S (ix_L X))) (wz (ir_out r)) x12 x13 x14 x15 x16 x17
             x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        (ix_F X) (wz Z_INFFAST) (ix_fc X) None m (seg_rom usegs)).
Proof.
  intros X s c r ra x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 m HMEM XO HRS HT.
  pose proof HMEM as ((jf & FRM) & STK & [ZS ST] & IN & OUT & MI & MU & WM).
  unfold iframe_cells in FRM; unfold iin in IN; unfold iout in OUT; unfold ix_W in MU; cbn [w_s w_c w_r] in *.
  pose proof HRS as HRS0. destruct HRS as (E1 & E2 & E3 & E4 & E5 & E6).
  unfold ff_typed in HT.
  rewrite <- E1, <- E2, <- E3, <- E4 in *. clear E1 E2 E3 E4.
  ix_open XO. unfold Z_INFFAST.
  assert (RH64 : 0 <= ir_hold r < 2^64).
  { destruct HT as (Pin & Pout & Rn & Rh & Rnh & Rin31 & Rp & Rl & Rpl & Rout31 & Rout & Rbeg & Bin & Bout & Bwin & Rb & Rhold & Rlb & Rdb & CPL & CPD & Rws & Rwh & Rwn & Rsane & Wnone & Wz & Whas). split; [lia|]. eapply Z.lt_le_trans; [exact (proj2 Rhold)|]. apply Z.pow_le_mono_r; lia. }
  rewrite <- E5, <- E6 in *. clear E5 E6.
  pose proof (av8_zlength (ix_input X) (arr_len (ix_input X)) ltac:(lia)) as LIN.
  pose proof (iout_bytes_length (ix_rest0 X) c (ic_next_out c) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  open_IST ST. open_isA GA. open_isT GT. open_izs ZS.
  pose proof (munch_refl [(bv_unsigned (ix_sp X) + -416, bv_unsigned (ix_sp X) + -416 + 160)] m) as MUf.
  pose proof (wmono_refl usegs m) as WMf.
  carve_frame 160%nat STK.
  zs. (* 0x22548 add sp,sp,-160 *)
  zs. (* 0x2254c sd ra,152(sp) *)
  zs. (* 0x22550 sd s0,144(sp) *)
  zs. (* 0x22554 sd s1,136(sp) *)
  zs. (* 0x22558 sd s2,128(sp) *)
  zs. (* 0x2255c sd s3,120(sp) *)
  zs. (* 0x22560 sd s4,112(sp) *)
  zs. (* 0x22564 sd s5,104(sp) *)
  zs. (* 0x22568 sd s6,96(sp) *)
  zs. (* 0x2256c sd s7,88(sp) *)
  zs. (* 0x22570 sd s8,80(sp) *)
  zs. (* 0x22574 sd s9,72(sp) *)
  zs. (* 0x22578 sd s10,64(sp) *)
  zs. (* 0x2257c sd s11,56(sp) *)
  zs. replace (bv_eqb (wz (il_S (ix_L X))) (wz 0)) with false by (symmetry; destruct (xo_stack _ XO) as (XA & XB & XC & XD & XE); apply ff_bz_ne; lia).  (* 0x22580 beqz a0 *)
  zs. (* 0x22584 and a2,a0,7 *)
  zs. replace (negb (bv_eqb (wz (Z.land (il_S (ix_L X)) 7)) (wz 0))) with false by (destruct (xo_stack _ XO) as (XA & XB & XC & XD & XE); rewrite (ff_land7 _ XE); reflexivity).  (* 0x22588 bnez a2 *)
  zs. (* 0x2258c lw a2,8(a0) *)
  zs. (* 0x22590 ld a6,0(a0) *)
  zs. (* 0x22594 add a2,a2,-5 *)
  zs. (* 0x22598 sll a2,a2,0x20 *)
  zs. (* 0x2259c srl a2,a2,0x20 *)
  zs. (* 0x225a0 add a2,a6,a2 *)
  zs. replace (bv_ltu (wz (il_NI (ix_L X) + ic_next_in c + Z.land (Z.land (ic_avail_in c + -5) 18446744073709551615) 4294967295)) (wz (il_NI (ix_L X) + ic_next_in c))) with false by (symmetry; destruct (xo_ni _ XO) as (NA & NB & NC); destruct (xo_stack _ XO) as (XA & XB & XC & XD & XE); unfold ff_typed in HT; destruct HT as (Pin & Pout & Rn & Rh & Rnh & Rin31 & Rp & Rl & Rpl & Rout31 & Rout & Rbeg & Bin & Bout & Bwin & Rb & Rhold & Rlb & Rdb & CPL & CPD & Rws & Rwh & Rwn & Rsane & Wnone & Wz & Whas); apply ff_ltu_false; [lia | apply Z.land_nonneg; right; lia | change 4294967295 with (Z.ones 32); rewrite Z.land_ones by lia; pose proof (Z.mod_pos_bound (Z.land (ic_avail_in c + -5) 18446744073709551615) (2^32) ltac:(lia)); lia]).  (* 0x225a4 bltu a2,a6 *)
  zs. (* 0x225a8 snez a3,a6 *)
  zs. (* 0x225ac seqz a4,a2 *)
  zs. (* 0x225b0 xor a3,a3,a4 *)
  zs. replace (bv_eqb (wz (Z.lxor (Z.b2z (0 <? il_NI (ix_L X) + ic_next_in c)) (Z.b2z (Z.land (il_NI (ix_L X) + ic_next_in c + Z.land (Z.land (ic_avail_in c + -5) 18446744073709551615) 4294967295) 18446744073709551615 <? 1)))) (wz 0)) with false by (symmetry; destruct (xo_ni _ XO) as (NA & NB & NC); destruct (xo_stack _ XO) as (XA & XB & XC & XD & XE); destruct HT as (Pin & Pout & Rn & Rh & Rnh & Rin31 & Rp & Rl & Rpl & Rout31 & Rout & Rbeg & Bin & Bout & Bwin & Rb & Rhold & Rlb & Rdb & CPL & CPD & Rws & Rwh & Rwn & Rsane & Wnone & Wz & Whas); assert (LB : 0 <= Z.land (Z.land (ic_avail_in c + -5) 18446744073709551615) 4294967295) by (apply Z.land_nonneg; right; lia); assert (LC : Z.land (Z.land (ic_avail_in c + -5) 18446744073709551615) 4294967295 < 2^32) by (change 4294967295 with (Z.ones 32); rewrite Z.land_ones by lia; apply Z.mod_pos_bound; lia); rewrite (ff_land64 (il_NI (ix_L X) + ic_next_in c + Z.land (Z.land (ic_avail_in c + -5) 18446744073709551615) 4294967295)) by lia; assert (E1 : (0 <? il_NI (ix_L X) + ic_next_in c) = true) by (apply Z.ltb_lt; lia); assert (E2 : (il_NI (ix_L X) + ic_next_in c + Z.land (Z.land (ic_avail_in c + -5) 18446744073709551615) 4294967295 <? 1) = false) by (apply Z.ltb_ge; lia); rewrite E1, E2; change (Z.lxor (Z.b2z true) (Z.b2z false)) with 1; apply ff_bz_ne; lia).  (* 0x225b4 beqz a3 *)
  zs. (* 0x225b8 lw a4,32(a0) *)
  zs. (* 0x225bc ld s6,24(a0) *)
  zs. (* 0x225c0 subw a1,a1,a4 *)
  zs. (* 0x225c4 sll a1,a1,0x20 *)
  zs. (* 0x225c8 srl a3,a1,0x20 *)
  zs. replace (bv_ltu (wz (il_NO (ix_L X) + ic_next_out c)) (wz (Z.land (Z.land (bv_swrap 32 (ir_out r - ic_avail_out c)) 18446744073709551615) 4294967295))) with false by (symmetry; destruct (xo_no _ XO) as (NO1 & NO2); destruct (xo_stack _ XO) as (XA & XB & XC & XD & XE); destruct HT as (Pin & Pout & Rn & Rh & Rnh & Rin31 & Rp & Rl & Rpl & Rout31 & Rout & Rbeg & Bin & Bout & Bwin & Rb & Rhold & Rlb & Rdb & CPL & CPD & Rws & Rwh & Rwn & Rsane & Wnone & Wz & Whas); apply ff_ltu_false2; [apply Z.land_nonneg; right; lia | rewrite ff_V, wrap32_swrap; lia | lia]).  (* 0x225cc bltu s6,a3 *)
  zs. (* 0x225d0 snez a1,s6 *)
  zs. (* 0x225d4 xor a5,s6,a3 *)
  zs. (* 0x225d8 seqz a5,a5 *)
  zs. (* 0x225dc xor a5,a1,a5 *)
  zs. replace (bv_eqb (wz (Z.lxor (Z.b2z (0 <? il_NO (ix_L X) + ic_next_out c)) (Z.b2z (Z.lxor (il_NO (ix_L X) + ic_next_out c) (Z.land (Z.land (bv_swrap 32 (ir_out r - ic_avail_out c)) 18446744073709551615) 4294967295) <? 1)))) (wz 0)) with false by (symmetry; destruct (xo_no _ XO) as (NO1 & NO2); destruct (xo_stack _ XO) as (XA & XB & XC & XD & XE); destruct HT as (Pin & Pout & Rn & Rh & Rnh & Rin31 & Rp & Rl & Rpl & Rout31 & Rout & Rbeg & Bin & Bout & Bwin & Rb & Rhold & Rlb & Rdb & CPL & CPD & Rws & Rwh & Rwn & Rsane & Wnone & Wz & Whas); assert (LV : 0 <= Z.land (Z.land (bv_swrap 32 (ir_out r - ic_avail_out c)) 18446744073709551615) 4294967295) by (apply Z.land_nonneg; right; lia); assert (LVA : Z.land (Z.land (bv_swrap 32 (ir_out r - ic_avail_out c)) 18446744073709551615) 4294967295 <= ic_next_out c) by (rewrite ff_V, wrap32_swrap; lia); assert (LX : Z.lxor (il_NO (ix_L X) + ic_next_out c) (Z.land (Z.land (bv_swrap 32 (ir_out r - ic_avail_out c)) 18446744073709551615) 4294967295) <> 0) by (intro H; apply ff_lx0 in H; lia); assert (LN : 0 <= Z.lxor (il_NO (ix_L X) + ic_next_out c) (Z.land (Z.land (bv_swrap 32 (ir_out r - ic_avail_out c)) 18446744073709551615) 4294967295)) by (apply Z.lxor_nonneg; split; lia); assert (E1 : (0 <? il_NO (ix_L X) + ic_next_out c) = true) by (apply Z.ltb_lt; lia); assert (E2 : (Z.lxor (il_NO (ix_L X) + ic_next_out c) (Z.land (Z.land (bv_swrap 32 (ir_out r - ic_avail_out c)) 18446744073709551615) 4294967295) <? 1) = false) by (apply Z.ltb_ge; lia); rewrite E1, E2; change (Z.lxor (Z.b2z true) (Z.b2z false)) with 1; apply ff_bz_ne; lia).  (* 0x225e0 beqz a5 *)
  zs. (* 0x225e4 add a4,a4,-257 *)
  zs. (* 0x225e8 sll a4,a4,0x20 *)
  zs. (* 0x225ec srl a4,a4,0x20 *)
  zs. (* 0x225f0 add s5,s6,a4 *)
  zs. replace (bv_ltu (wz (il_NO (ix_L X) + ic_next_out c + Z.land (Z.land (ic_avail_out c + -257) 18446744073709551615) 4294967295)) (wz (il_NO (ix_L X) + ic_next_out c))) with false by (symmetry; destruct (xo_no _ XO) as (NO1 & NO2); destruct (xo_stack _ XO) as (XA & XB & XC & XD & XE); destruct HT as (Pin & Pout & Rn & Rh & Rnh & Rin31 & Rp & Rl & Rpl & Rout31 & Rout & Rbeg & Bin & Bout & Bwin & Rb & Rhold & Rlb & Rdb & CPL & CPD & Rws & Rwh & Rwn & Rsane & Wnone & Wz & Whas); apply ff_ltu_false; [lia | apply Z.land_nonneg; right; lia | change 4294967295 with (Z.ones 32); rewrite Z.land_ones by lia; pose proof (Z.mod_pos_bound (Z.land (ic_avail_out c + -257) 18446744073709551615) (2^32) ltac:(lia)); lia]).  (* 0x225f4 bltu s5,s6 *)
  zs. (* 0x225f8 seqz a4,s5 *)
  zs. (* 0x225fc xor a1,a1,a4 *)
  zs. replace (bv_eqb (wz (Z.lxor (Z.b2z (0 <? il_NO (ix_L X) + ic_next_out c)) (Z.b2z (Z.land (il_NO (ix_L X) + ic_next_out c + Z.land (Z.land (ic_avail_out c + -257) 18446744073709551615) 4294967295) 18446744073709551615 <? 1)))) (wz 0)) with false by (symmetry; destruct (xo_no _ XO) as (NO1 & NO2); destruct (xo_stack _ XO) as (XA & XB & XC & XD & XE); destruct HT as (Pin & Pout & Rn & Rh & Rnh & Rin31 & Rp & Rl & Rpl & Rout31 & Rout & Rbeg & Bin & Bout & Bwin & Rb & Rhold & Rlb & Rdb & CPL & CPD & Rws & Rwh & Rwn & Rsane & Wnone & Wz & Whas); assert (LB : 0 <= Z.land (Z.land (ic_avail_out c + -257) 18446744073709551615) 4294967295) by (apply Z.land_nonneg; right; lia); assert (LC : Z.land (Z.land (ic_avail_out c + -257) 18446744073709551615) 4294967295 < 2^32) by (change 4294967295 with (Z.ones 32); rewrite Z.land_ones by lia; apply Z.mod_pos_bound; lia); rewrite (ff_land64 (il_NO (ix_L X) + ic_next_out c + Z.land (Z.land (ic_avail_out c + -257) 18446744073709551615) 4294967295)) by lia; assert (E1 : (0 <? il_NO (ix_L X) + ic_next_out c) = true) by (apply Z.ltb_lt; lia); assert (E2 : (il_NO (ix_L X) + ic_next_out c + Z.land (Z.land (ic_avail_out c + -257) 18446744073709551615) 4294967295 <? 1) = false) by (apply Z.ltb_ge; lia); rewrite E1, E2; change (Z.lxor (Z.b2z true) (Z.b2z false)) with 1; apply ff_bz_ne; lia).  (* 0x22600 beqz a1 *)
  zs. (* 0x22604 ld a1,56(a0) *)
  zs. replace (bv_eqb (wz (il_As (ix_L X))) (wz 0)) with false by (symmetry; destruct (xo_state _ XO) as (SA & SB); destruct (xo_stack _ XO) as (XA & XB & XC & XD & XE); apply ff_bz_ne; lia).  (* 0x22608 beqz a1 *)
  zs. (* 0x2260c and a4,a1,7 *)
  zs. replace (negb (bv_eqb (wz (Z.land (il_As (ix_L X)) 7)) (wz 0))) with false by (pose proof (xo_al _ XO) as AL; rewrite (ff_land7 (il_As (ix_L X)) ltac:(lia)); reflexivity).  (* 0x22610 bnez a4 *)
  zs. (* 0x22614 lw t0,136(a1) *)
  zs. (* 0x22618 li a4,32 *)
  zs. br_cases K11. 1: { exfalso; destruct HT as (Pin & Pout & Rn & Rh & Rnh & Rin31 & Rp & Rl & Rpl & Rout31 & Rout & Rbeg & Bin & Bout & Bwin & Rb & Rhold & Rlb & Rdb & CPL & CPD & Rws & Rwh & Rwn & Rsane & Wnone & Wz & Whas); pose proof (xo_stack _ XO) as XS; destruct XS as (XA & XB & XC & XD & XE); lia. }  (* 0x2261c bgeu t0,a4,22d18 <inflate_fast+0x7d0> *)
  zs. (* 0x22620 lw t2,140(a1) *)
  zs. (* 0x22624 li a7,31 *)
  zs. br_cases K12. 1: { exfalso; destruct HT as (Pin & Pout & Rn & Rh & Rnh & Rin31 & Rp & Rl & Rpl & Rout31 & Rout & Rbeg & Bin & Bout & Bwin & Rb & Rhold & Rlb & Rdb & CPL & CPD & Rws & Rwh & Rwn & Rsane & Wnone & Wz & Whas); pose proof (xo_stack _ XO) as XS; destruct XS as (XA & XB & XC & XD & XE); lia. }  (* 0x22628 bltu a7,t2,22d18 <inflate_fast+0x7d0> *)
  zs. (* 0x2262c sub a3,s6,a3 *)
  zs. (* 0x22630 sd a3,32(sp) *)
  zs. (* 0x22634 lw t4,72(a1) *)
  zs. (* 0x22638 lw a3,76(a1) *)
  zs. (* 0x2263c sd a3,24(sp) *)
  zs. (* 0x22640 lw t3,80(a1) *)
  zs. (* 0x22644 ld a3,88(a1) *)
  zs. (* 0x22648 sd a3,40(sp) *)
  zs. (* 0x2264c ld a4,96(a1) *)
  zs. (* 0x22650 lw a5,104(a1) *)
  zs. (* 0x22654 ld t5,120(a1) *)
  zs. (* 0x22658 ld t6,128(a1) *)
  zs. (* 0x2265c li s0,-1 *)
  zs. (* 0x22660 lui a3,0x2 *)
  zs. (* 0x22664 li s1,14 *)
  zs. (* 0x22668 li s2,2 *)
  zs. (* 0x2266c li s3,63 *)
  zs. (* 0x22670 sllw t0,s0,t0 *)
  zs. (* 0x22674 sllw t1,s0,t2 *)
  zs. (* 0x22678 addw a3,a3,-1032 # 1bf8 <crc_table-0xeaf8> *)
  zs. (* 0x2267c not s4,t0 *)
  zs. (* 0x22680 not t0,t1 *)
  zs. (* 0x22684 sd t0,48(sp) *)
  zs. (* 0x22688 add a3,a1,a3 *)
  zs. (* 0x2268c sd a3,16(sp) *)
  zs. (* 0x22690 sd t4,8(sp) *)
  zs. (* 0x22694 add t4,t3,t4 *)
  zs. (* 0x22698 sd t4,0(sp) *)
  zs. (* 0x2269c not s8,t5 *)
  zs. (* 0x226a0 not s9,t6 *)
  zs. (* 0x226a4 snez s10,t5 *)
  rewrite !clang_mask32 by lia. rewrite <- !(zmask_ones (is_lenbits s)) by lia. rewrite <- !(zmask_ones (is_distbits s)) by lia.
  itr_groups MUf WMf.
  apply evt_done. eexists _, _, _, _, _, _, _, _, _. split.
  { eapply FFL_intro; unfold ff_sp; cbn [ffx_of x_last x_end x_beg x_lmask x_dmask ff0_of f_hold f_in f_out f_bits]; ffreg. }
  split; [exact MUf|]. split; [exact WMf|]. split; [assumption|].
  split.
  { unfold FFM, FFMg. cbn [ff0_of f_ob f_out].
    split; [assert (EA : il_NO (ix_L X) + ic_next_out c + - Z.land (Z.land (bv_swrap 32 (ir_out r - ic_avail_out c)) 18446744073709551615) 4294967295 = il_NO (ix_L X) + x_beg (ffx_of s c r)) by (unfold ffx_of; cbn [x_beg]; rewrite ff_V, wrap32_swrap; lia); assert (ED : x_dmask (ffx_of s c r) = Z.ones (is_distbits s)) by (destruct HT as (Pin & Pout & Rn & Rh & Rnh & Rin31 & Rp & Rl & Rpl & Rout31 & Rout & Rbeg & Bin & Bout & Bwin & Rb & Rhold & Rlb & Rdb & CPL & CPD & Rws & Rwh & Rwn & Rsane & Wnone & Wz & Whas); unfold ffx_of; cbn [x_dmask]; apply zmask_ones; lia); rewrite EA in FR; rewrite (clang_mask32 (is_distbits s)) in FR by lia; unfold ff_sp, ff_frame_cells; cbn [fs_ra fs_x8 fs_x9 fs_x18 fs_x19 fs_x20 fs_x21 fs_x22 fs_x23 fs_x24 fs_x25 fs_x26 fs_x27]; rewrite ED; exact FR|].
    split; [unfold isA, isA_cells; exact GA|].
    split; [exists padT; exact GT|].
    split; [eexists _, _, _, _, _; unfold izs_call_cells, izs_priv_cells, Z_ZCALLOC, Z_ZCFREE; cbn [app]; exact ZS|].
    split; [exact Gc|]. split; [eapply iwin_munch; [exact Gwin | exact MUf | exact WMf | intros NE; destruct HT as (Pin & Pout & Rn & Rh & Rnh & Rin31 & Rp & Rl & Rpl & Rout31 & Rout & Rbeg & Bin & Bout & Bwin & Rb & Rhold & Rlb & Rdb & CPL & CPD & Rws & Rwh & Rwn & Rsane & Wnone & Wz & Whas); pose proof (Whas NE) as HASW; pose proof (xo_win _ XO HASW) as WW; cbn [disjoint_from]; lia]|]. split; [unfold iin; exact IN|].
    split; [unfold iout; rewrite (iout_bytes_ext _ (icset_outbuf c (ic_outbuf c)) c) by reflexivity; exact OUT|].
    split; [assumption|]. split; [exact ARRS| exact LAY]. }
  split; [exists jf; unfold iframe_cells; unfold ff_restored in HRS0; destruct HRS0 as (_ & _ & _ & H4 & _ & _); rewrite <- H4; destruct FRM as (jq & FRMq); exists jq; eapply (rw_cells_transport _ _ _ _ _ _ FRMq MUf WMf); cbn [disjoint_from cells_size]; lia|].
  split; [unfold ff_sp; exact STK|].
  split; [exact Gl| exact Gw].
Qed.
