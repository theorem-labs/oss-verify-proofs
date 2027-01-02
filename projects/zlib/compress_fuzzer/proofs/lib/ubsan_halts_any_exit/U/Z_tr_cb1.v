                                                  
(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the binaries of zlib/compress_fuzzer. *)



From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.P Require Import Z_kit.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.U Require Import Z_dview Z_drep Z_dkit Z_trees_iface Z_tr_kit Z_tr_rod Z_tr_emit Z_ukit.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.Z Require Import ZIface DeflateState Trees TreesTab SendModel BitsModel BitsModel2 FillWinModel TrSmallModel CompressModel.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit Require KReplay.
(* kr_t_Z_tr_cb1: the encoded 1.3.1 proofs, dropped with them *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Definition CB_TRAP : Z := 0x1df08.
Definition ucbR (L : dlay) (LT DT sx : Z) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) :=
  mkR ra sp gp tp (wz (-20)) (wz 256) (wz 4) s0 s1 (wz (dl_As L)) (wz LT) (wz DT) (wz (dl_As L + 5888)) (wz sx) (wz 1) (wz 16) (wz 31)
      s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (wz 65535) (wz 72944) (wz 18446744073709478671) (wz 32768).

Definition ucb_post (EXIT : Z) (L : dlay) (s : deflate_state) (LT DT sx : Z) (PB : arr) (PD BB BV : Z)
    (ra sp gp tp s11 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem) : machine_state -> Prop :=
  fun ms' => exists s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 wbb m',
    ms' = MS (ucbR L LT DT sx ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) F (wz EXIT) fc None m' (seg_rom usegs)
    /\ munch (Wem L) m m' /\ wmono usegs m m' /\ mem_inv usegs m'
    /\ EM m' L s PB PD wbb (wz BV) /\ bv_unsigned wbb mod 2^16 = BB mod 2^16.

Definition cb_S6_post (L : dlay) (s : deflate_state) (PB : arr) (PD BB BV : Z)
    (ra sp gp tp t1 t2 a3 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem) : machine_state -> Prop :=
  fun ms' => exists t0 s0 s1 a0 a1 a2 a4 a5 a6 a7 wbb m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz 0x1ded4) fc None m' (seg_rom usegs)
    /\ munch (Wem L) m m' /\ wmono usegs m m' /\ mem_inv usegs m'
    /\ EM m' L s PB PD wbb (wz BV) /\ bv_unsigned wbb mod 2^16 = BB mod 2^16.

Lemma unsigned_wz_pos : forall z, 0 <= z < 2^64 -> bv_unsigned (wz z) = z.
Proof. intros z H. apply unsigned_lit. exact H. Qed.
Lemma unsigned_wz_neg : forall z, - 2^63 <= z < 0 -> bv_unsigned (wz z) = z + 2^64.
Proof.
  intros z Hz. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 64) with (2^64).
  rewrite <- (Z.mod_add z 1 (2^64)) by lia. apply Z.mod_small. lia.
Qed.
Lemma land1_mod : forall a, Z.land a 1 = a mod 2.
Proof. intro a. pose proof (Z.land_ones a 1 ltac:(lia)) as H. unfold Z.ones in H. rewrite Z.pow_1_r in H.
  replace (Z.pred 2) with 1 in H by reflexivity. exact H. Qed.
Lemma lxor_low : forall x, 0 <= x <= 31 -> Z.lxor x 18446744073709551615 mod 32 = 31 - x.
Proof.
  intros x Hx. assert (x = 0 \/ x = 1 \/ x = 2 \/ x = 3 \/ x = 4 \/ x = 5 \/ x = 6 \/ x = 7 \/ x = 8 \/ x = 9 \/ x = 10 \/ x = 11 \/ x = 12 \/ x = 13 \/ x = 14 \/ x = 15 \/ x = 16 \/ x = 17 \/ x = 18 \/ x = 19 \/ x = 20 \/ x = 21 \/ x = 22 \/ x = 23 \/ x = 24 \/ x = 25 \/ x = 26 \/ x = 27 \/ x = 28 \/ x = 29 \/ x = 30 \/ x = 31) by lia.
  destruct H as [->|H]; [reflexivity|]. destruct H as [->|H]; [reflexivity|]. destruct H as [->|H]; [reflexivity|]. destruct H as [->|H]; [reflexivity|]. destruct H as [->|H]; [reflexivity|]. destruct H as [->|H]; [reflexivity|]. destruct H as [->|H]; [reflexivity|]. destruct H as [->|H]; [reflexivity|]. destruct H as [->|H]; [reflexivity|]. destruct H as [->|H]; [reflexivity|]. destruct H as [->|H]; [reflexivity|]. destruct H as [->|H]; [reflexivity|]. destruct H as [->|H]; [reflexivity|]. destruct H as [->|H]; [reflexivity|]. destruct H as [->|H]; [reflexivity|]. destruct H as [->|H]; [reflexivity|]. destruct H as [->|H]; [reflexivity|]. destruct H as [->|H]; [reflexivity|]. destruct H as [->|H]; [reflexivity|]. destruct H as [->|H]; [reflexivity|]. destruct H as [->|H]; [reflexivity|]. destruct H as [->|H]; [reflexivity|]. destruct H as [->|H]; [reflexivity|]. destruct H as [->|H]; [reflexivity|]. destruct H as [->|H]; [reflexivity|]. destruct H as [->|H]; [reflexivity|]. destruct H as [->|H]; [reflexivity|]. destruct H as [->|H]; [reflexivity|]. destruct H as [->|H]; [reflexivity|]. destruct H as [->|H]; [reflexivity|]. destruct H as [->|H]; [reflexivity|]. subst x; reflexivity.
Qed.

Lemma a5_nz : forall V BV, 0 <= V < 32768 -> 0 <= BV <= 16 ->
  Z.land (Z.b2z (BV <? 32)) (Z.b2z (bv_swrap 32 (bv_wrap 32 V ≫ (Z.lxor BV 18446744073709551615 mod 32)) mod 18446744073709551616 <? 1)) = 1.
Proof.
  intros V BV HV HB. rewrite lxor_low by lia.
  replace (bv_wrap 32 V) with V by (unfold bv_wrap, bv_modulus; cbn; symmetry; apply Z.mod_small; lia).
  rewrite Z.shiftr_div_pow2 by lia.
  assert (2^15 <= 2^(31-BV)) by (apply Z.pow_le_mono_r; lia).
  rewrite (Z.div_small V (2^(31-BV))) by lia.
  replace (bv_swrap 32 0) with 0 by reflexivity.
  rewrite (proj2 (Z.ltb_lt BV 32) ltac:(lia)). reflexivity.
Qed.
Ltac ubn K := rewrite ?land1_mod, ?unsigned_wz_pos, ?unsigned_wz_neg, ?unsigned_lit in K by lia.
Ltac zb K := zstep; br_cases K; [exfalso; ubn K; lia |]; ubn K.
Ltac ltb1 K := match type of K with context[?a <? 1] => rewrite (proj2 (Z.ltb_ge a 1) ltac:(lia)) in K end.
Ltac lx K := ltb1 K; change (Z.b2z false) with 0 in K; rewrite Z.lxor_0_r in K.
Ltac gx a b K := rewrite (proj2 (Z.ltb_lt 0 a) ltac:(lia)), (proj2 (Z.ltb_ge b 1) ltac:(lia)) in K; change (Z.lxor (Z.b2z true) (Z.b2z false)) with 1 in K; change (Z.b2z false) with 0 in K.
Ltac eqself := repeat match goal with |- context [bv_eqb ?a ?a] => replace (bv_eqb a a) with true by (unfold bv_eqb; symmetry; apply Z.eqb_refl) end; cbn [negb].
Lemma eqb_swrap : forall l BV, 0 <= l <= 16 -> 0 <= BV <= 16 ->
  bv_eqb (wz (bv_swrap 32 ((l + BV) mod 18446744073709551616 + -16))) (wz (l + BV + -16)) = true.
Proof.
  intros l BV Hl HB. rewrite (Z.mod_small (l + BV) 18446744073709551616) by lia.
  rewrite bv_swrap_small. - unfold bv_eqb. apply Z.eqb_refl.
  - unfold bv_half_modulus, bv_modulus. cbn [Z.of_N Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul]. lia.
Qed.
Ltac gy K := change (Z.lxor (Z.b2z true) (Z.b2z false)) with 1 in K; change (Z.b2z false) with 0 in K.
Ltac zg a b K := rewrite (proj2 (Z.ltb_lt 0 a) ltac:(lia)), (proj2 (Z.ltb_ge b 1) ltac:(lia)); zstep; br_cases K; [exfalso; gy K; ubn K; lia |]; gy K; ubn K.
Ltac zbx K := zstep; br_cases K; [exfalso; lx K; ubn K; lia |]; lx K; ubn K.

Lemma cb_S1 : forall (L : dlay) (s : deflate_state) (lfc ldl : arr) (LT DT sx lc : Z) (PB : arr) (PD BB BV : Z) (wbb : word)
    (ra sp gp tp s0 s1 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  EM m L s PB PD wbb (wz BV) -> bv_unsigned wbb mod 2^16 = BB mod 2^16 -> mem_inv usegs m -> dlay_ok L ->
  ct_readable (Wem L) m LT lfc ldl 286 -> 0 <= lc < 286 -> 0 < LT -> LT + 4 * 286 < 2^63 -> LT mod 2 = 0 ->
  0 <= arr_get lfc lc < 32768 -> 0 <= arr_get ldl lc <= 16 ->
  0 <= BV <= 16 -> 0 <= PD -> (16 - arr_get ldl lc < BV -> PD + 2 <= 65536) ->
  evt usegs (ucb_post 0x1d768 L s LT DT sx (sbF_PB PB PD BB BV (arr_get lfc lc) (arr_get ldl lc)) (sbF_PD PD BV (arr_get ldl lc))
                          (sbF_BB BB BV (arr_get lfc lc) (arr_get ldl lc)) (sbF_BV BV (arr_get ldl lc)) ra sp gp tp s11 F fc m)
      (MS (ucbR L LT DT sx ra sp gp tp s0 s1 (wz lc) s3 s4 s5 s6 s7 s8 s9 s10 s11) F (wz 0x1d8e0) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros EMH HBB MI LAY RDL Rlc RLT1 RLT2 RLTm RV Rl RBV RPD ROOM.
  pose proof (munch_refl (Wem L) m) as MU. pose proof (wmono_refl usegs m) as WM.
  lay_open LAY. open_EM EMH.
  destruct (RDL m (munch_refl _ _) (wmono_refl _ _) MI lc Rlc) as [RDc RDl].
  unfold ucbR. zs2. zs2. shl_norm. zb K1. zs2. zs2. zbx K2. zb K3. zs2. zb K4.
  zs2. zs2. zs2. zs2. zs2. zs2. zs2. zs2. zs2.
  zstep. br_cases K5.
  -
    set (V := arr_get lfc lc) in *. set (l := arr_get ldl lc) in *. clearbody V l.
    rewrite ?(zx16_small l), ?(unsigned_wz_pos l) by lia.
    zstep. br_cases K6; [exfalso; rewrite (zx16_small V) in K6 by lia; rewrite (unsigned_wz_pos V) in K6 by lia;
      rewrite (a5_nz V BV) in K6 by lia; rewrite (unsigned_wz_pos 1) in K6 by lia; rewrite (unsigned_wz_pos 0) in K6 by lia; lia |].
    ubn K6. zs2. zs2. zs2. sb_or w LO BB ltac:(rewrite lo16_sx16; exact HBB).
    zs2. zs2. zs2.
    apply evt_done. unfold ucb_post, sbF_PB, sbF_PD, sbF_BB, sbF_BV.
    rewrite (zx16_small l) in K5 by lia. rewrite (unsigned_wz_pos l) in K5 by lia.
    rewrite (signed_wz BV) in K5 by lia. rewrite (signed_wz (16 - l)) in K5 by lia.
    rewrite (proj2 (Z.ltb_ge (16 - l) BV) ltac:(lia)). do 13 eexists.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|].
    split; [close_EM GA GD Gpend| rewrite ?(zx16_small V), ?(unsigned_wz_pos V) in LO by lia; exact LO].
  -
    set (V := arr_get lfc lc) in *. set (l := arr_get ldl lc) in *. clearbody V l.
    rewrite (zx16_small l) in K5 by lia. rewrite (unsigned_wz_pos l) in K5 by lia.
    rewrite (signed_wz BV) in K5 by lia. rewrite (signed_wz (16 - l)) in K5 by lia.
    zstep. br_cases K7; [exfalso; rewrite (zx16_small V) in K7 by lia; rewrite (unsigned_wz_pos V) in K7 by lia;
      rewrite (a5_nz V BV) in K7 by lia; rewrite (unsigned_wz_pos 1) in K7 by lia; rewrite (unsigned_wz_pos 0) in K7 by lia; lia |].
    ubn K7. zs2. zs2. zs2. zs2. zs2. sb_or w LO BB ltac:(rewrite lo16_sx16; exact HBB).
    zs2. zs2. zs2. zs2. zstep. br_cases K8; [exfalso; lia |]. ubn K8. zs2. zs2. zs2.
    zg (dl_Ab L) (dl_Ab L + PD) K9. zb K10.
    rewrite ?(zx16_small V), ?(unsigned_wz_pos V) in LO by lia.
    sbf_b0 L Gpend PB PD (nbv BB BV V) LO.
    zs2. zs2. rd_c2 GD 55%nat 1. zs. zs2. zs2. zs2.
    zb K11. zs2. zs2. zs2. zg (dl_Ab L) (dl_Ab L + (PD + 1)) K12. zb K13.
    pb_store Gpend (arr_set PB PD (wrap8 (Z.land (nbv BB BV V) 255))) 65536 (dl_Ab L) (PD + 1) (wrap8 (Z.shiftr (wrap16 (nbv BB BV V)) 8)) ltac:(apply hi8_lo16; exact LO).
    zs2. zs2. zs2. zs2. eqself. zs2. zb K15. zs2. assert (0 <= 16 - BV < 32) by lia. assert (0 <= V < 2^16) by lia. rewrite srlw_val16; [ | rewrite (zx16_small V), (unsigned_wz_pos V) by lia; lia | lia ].
    zs2. zs2. zs2. zs2.
    zstep. rewrite ?(zx16_small l), ?(unsigned_wz_pos l) by lia. rewrite eqb_swrap by lia.
    zstep. reg_as (l + BV + -16) (BV + l - 16). rewrite ?(zx16_small V), ?(unsigned_wz_pos V) in GD by lia.
    apply evt_done. unfold ucb_post, sbF_PB, sbF_PD, sbF_BB, sbF_BV. rewrite !(proj2 (Z.ltb_lt _ _)) by lia. do 13 eexists.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|].
    split; [close_EM GA GD Gpend| apply lo16_unsigned_wz].
Qed.


Lemma cb_S6 : forall (L : dlay) (s : deflate_state) (lfc ldl : arr) (LT V l : Z) (PB : arr) (PD BB BV : Z) (wbb : word)
    (ra sp gp tp t0 t1 t2 s0 s1 a2 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  V = arr_get lfc 256 -> l = arr_get ldl 256 ->
  EM m L s PB PD wbb (wz BV) -> bv_unsigned wbb mod 2^16 = BB mod 2^16 -> mem_inv usegs m -> dlay_ok L ->
  ct_readable (Wem L) m LT lfc ldl 286 -> 0 < LT -> LT + 4 * 286 < 2^63 -> LT mod 2 = 0 ->
  0 <= V < 32768 -> 0 <= l <= 16 ->
  0 <= BV <= 16 -> 0 <= PD -> (16 - l < BV -> PD + 2 <= 65536) ->
  evt usegs (cb_S6_post L s (sbF_PB PB PD BB BV V l) (sbF_PD PD BV l) (sbF_BB BB BV V l) (sbF_BV BV l)
                ra sp gp tp t1 t2 (wz (dl_As L + 5888)) s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz (dl_As L)) (wz LT) a2 (wz (dl_As L + 5888)) a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz 0x1ddb4) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros EV El EMH HBB MI LAY RDL RLT0 RLT2 RLTm RV Rl RBV RPD ROOM.
  pose proof (munch_refl (Wem L) m) as MU. pose proof (wmono_refl usegs m) as WM.
  lay_open LAY. open_EM EMH.
  destruct (RDL m (munch_refl _ _) (wmono_refl _ _) MI 256 ltac:(lia)) as [RDc RDl].
  rewrite <- EV in RDc. rewrite <- El in RDl. subst V l.
  zb K1. zs2. zb K2. zs2. zs2. zb K3. zs2. zs2. zb K4.
  zs2. zs2. zs2. zs2. zs2. zs2. zs2. zs2. zs2. zs2.
  zstep. br_cases K5.
  -
    set (V := arr_get lfc 256) in *. set (l := arr_get ldl 256) in *. clearbody V l.
    rewrite ?(zx16_small l), ?(unsigned_wz_pos l) by lia.
    zstep. br_cases K6; [exfalso; rewrite (zx16_small V) in K6 by lia; rewrite (unsigned_wz_pos V) in K6 by lia;
      rewrite (a5_nz V BV) in K6 by lia; rewrite (unsigned_wz_pos 1) in K6 by lia; rewrite (unsigned_wz_pos 0) in K6 by lia; lia |].
    ubn K6. zs2. zs2. zs2. sb_or w LO BB ltac:(rewrite lo16_sx16; exact HBB).
    zs2. zs2. zs2.
    apply evt_done. unfold cb_S6_post, sbF_PB, sbF_PD, sbF_BB, sbF_BV.
    rewrite (zx16_small l) in K5 by lia. rewrite (unsigned_wz_pos l) in K5 by lia.
    rewrite (signed_wz BV) in K5 by lia. rewrite (signed_wz (16 - l)) in K5 by lia.
    rewrite (proj2 (Z.ltb_ge (16 - l) BV) ltac:(lia)). do 12 eexists.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|].
    split; [close_EM GA GD Gpend| rewrite ?(zx16_small V), ?(unsigned_wz_pos V) in LO by lia; exact LO].
  -
    set (V := arr_get lfc 256) in *. set (l := arr_get ldl 256) in *. clearbody V l.
    rewrite (zx16_small l) in K5 by lia. rewrite (unsigned_wz_pos l) in K5 by lia.
    rewrite (signed_wz BV) in K5 by lia. rewrite (signed_wz (16 - l)) in K5 by lia.
    zstep. br_cases K7; [exfalso; rewrite (zx16_small V) in K7 by lia; rewrite (unsigned_wz_pos V) in K7 by lia;
      rewrite (a5_nz V BV) in K7 by lia; rewrite (unsigned_wz_pos 1) in K7 by lia; rewrite (unsigned_wz_pos 0) in K7 by lia; lia |].
    ubn K7. zs2. zs2. zs2. zs2. zs2. sb_or w LO BB ltac:(rewrite lo16_sx16; exact HBB).
    zs2. zs2. zs2. zs2. zstep. br_cases K8; [exfalso; lia |]. ubn K8. zs2. zs2. zs2.
    zg (dl_Ab L) (dl_Ab L + PD) K9. zb K10.
    rewrite ?(zx16_small V), ?(unsigned_wz_pos V) in LO by lia.
    sbf_b0 L Gpend PB PD (nbv BB BV V) LO.
    zs2. zs2. rd_c2 GD 55%nat 1. zs. zs2. zs2. zs2.
    zb K11. zs2. zs2. zs2. zg (dl_Ab L) (dl_Ab L + (PD + 1)) K12. zb K13.
    pb_store Gpend (arr_set PB PD (wrap8 (Z.land (nbv BB BV V) 255))) 65536 (dl_Ab L) (PD + 1) (wrap8 (Z.shiftr (wrap16 (nbv BB BV V)) 8)) ltac:(apply hi8_lo16; exact LO).
    zs2. zs2. zs2. zs2. zs2. eqself. zs2. zs2. zb K15. zs2. assert (0 <= 16 - BV < 32) by lia. assert (0 <= V < 2^16) by lia. rewrite srlw_val16; [ | rewrite (zx16_small V), (unsigned_wz_pos V) by lia; lia | lia ].
    zs2. zs2. zs2. zs2.
    zstep. rewrite ?(zx16_small l), ?(unsigned_wz_pos l) by lia. rewrite eqb_swrap by lia.
    zstep. reg_as (l + BV + -16) (BV + l - 16). rewrite ?(zx16_small V), ?(unsigned_wz_pos V) in GD by lia.
    apply evt_done. unfold cb_S6_post, sbF_PB, sbF_PD, sbF_BB, sbF_BV. rewrite !(proj2 (Z.ltb_lt _ _)) by lia. do 12 eexists.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|].
    split; [close_EM GA GD Gpend| apply lo16_unsigned_wz].
Qed.
