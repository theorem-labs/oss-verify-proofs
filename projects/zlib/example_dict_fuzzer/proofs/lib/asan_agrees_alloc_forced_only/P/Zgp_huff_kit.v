(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs. *)
(* Modified by Theorem Labs, 2026-11: its module paths are now those of lib/asan_agrees_alloc_forced_only/. *)
From Stdlib Require Import ZArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac Image ZBridge SysStep ITree Nodes Decode Arr FP StoreFast.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import InitMem Z_kit Z_dview Zp_drep Zp_dkit Zp_trees_iface Zp_defl_iface Zp_slow_kit Zgp_fast_kit Zgp_defl_iface3.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState DeflateLz DeflateBlk FillWinModel.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Definition Z_HUFF_AOUT : Z := 0x18aa8.
Definition Z_HUFF_HEAD : Z := 0x18ab4.
Definition Z_HUFF_LIT : Z := 0x18acc.
Definition Z_HUFF_FBA : Z := 0x18b60.
Definition Z_HUFF_FEXIT : Z := 0x18c1c.
Definition Z_HUFF_TAIL : Z := 0x18c20.
Definition Z_HUFF_FBB : Z := 0x18c2c.
Definition Z_HUFF_SYMC : Z := 0x18c4c.
Definition Z_HUFF_FBC : Z := 0x18c54.
Definition Z_HUFF_FINB : Z := 0x18d08.
Definition Z_HUFF_FINC : Z := 0x18dd0.
Definition Z_HUFF_BDONE : Z := 0x18ddc.
Definition Z_HUFF_EPI : Z := 0x18de0.

Definition huff_frame (j0 : list byte) (r : sregs) : list cell :=
  [CB 8 j0; C8 (r_s7 r); C8 (r_s6 r); C8 (r_s5 r); C8 (r_s4 r); C8 (r_s3 r); C8 (r_s2 r); C8 (r_s1 r); C8 (r_s0 r); C8 (r_ra r)].

Definition huffR (L : dlay) (flush : Z) (r : sregs) (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x23 x24 x28 x29 x30 x31 : word) : bvmap 5 word :=
  mkR x1 (wz (bv_unsigned (r_sp r) + -80)) (r_gp r) (r_tp r) x5 x6 x7 (wz (dl_As L)) (wz flush) x10 x11 x12 x13 x14 x15 x16 x17 x18 x19
      (wz 4294967295) (wz (dl_As L + 5888)) (wz (dl_As L + 212)) x23 (r_s8 r) (r_s9 r) (r_s10 r) (r_s11 r) x28 x29 x30 x31.

Definition HINV (L : dlay) (flush : Z) (rest0 : list byte) (lo : Z) (r : sregs) (me : mem) (X : deflate_state) (m : mem) : Prop :=
  DREP m L X /\ dout m L rest0 (ds_strm X) /\ Box (length (cs_out_rev (ds_strm X)) <= length rest0)%nat
  /\ (exists j0, rw_cells psegs m (bv_unsigned (r_sp r) + -80) (huff_frame j0 r))
  /\ stk psegs m lo (bv_unsigned (r_sp r) + -80)
  /\ munch (slow_W L rest0 lo r) me m /\ wmono psegs me m /\ mem_inv psegs m.

Definition HK (L : dlay) (flush : Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem)
    (Q : machine_state -> Prop) (pc : Z) (X : deflate_state) : Prop :=
  forall (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y23 y28 y29 y30 y31 : word) (m' : mem),
    HINV L flush rest0 lo r me X m' ->
    evt psegs Q (MS (huffR L flush r y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y23 (r_s8 r) y28 y29 y30 y31) F (wz pc) fc None m' (seg_rom psegs)).

Definition HKA (L : dlay) (flush : Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem)
    (Q : machine_state -> Prop) (X : deflate_state) : Prop :=
  forall (y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y18 y19 y23 y28 y29 y30 y31 : word) (m' : mem),
    HINV L flush rest0 lo r me X m' ->
    evt psegs Q (MS (huffR L flush r y1 y5 y6 y7 (wz (ds_strstart X)) y11 y12 y13 y14 y15 y16 y17 y18 y19 y23 (r_s8 r) y28 y29 y30 y31) F (wz Z_HUFF_FBA) fc None m' (seg_rom psegs)).

Definition HKs (L : dlay) (flush : Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem)
    (Q : machine_state -> Prop) (pc : Z) (X : deflate_state) : Prop :=
  forall (y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y23 y28 y29 y30 y31 : word) (m' : mem),
    HINV L flush rest0 lo r me X m' ->
    evt psegs Q (MS (mkR y1 (wz (bv_unsigned (r_sp r) + -80)) (r_gp r) (r_tp r) y5 y6 y7 (wz (dl_As L)) y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19
                          y20 (wz (dl_As L + 5888)) (wz (dl_As L + 212)) y23 (r_s8 r) (r_s9 r) (r_s10 r) (r_s11 r) y28 y29 y30 y31)
                     F (wz pc) fc None m' (seg_rom psegs)).

Definition HKret (L : dlay) (flush : Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem)
    (Q : machine_state -> Prop) (code : Z) (X : deflate_state) : Prop :=
  forall (y1 y5 y6 y7 y8 y9 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y28 y29 y30 y31 : word) (m' : mem),
    HINV L flush rest0 lo r me X m' ->
    evt psegs Q (MS (mkR y1 (wz (bv_unsigned (r_sp r) + -80)) (r_gp r) (r_tp r) y5 y6 y7 y8 y9 (wz code) y11 y12 y13 y14 y15 y16 y17 y18 y19
                          y20 y21 y22 y23 (r_s8 r) (r_s9 r) (r_s10 r) (r_s11 r) y28 y29 y30 y31)
                     F (wz Z_HUFF_EPI) fc None m' (seg_rom psegs)).

Lemma sx32_wz_big : forall v, 2^31 <= v < 2^32 -> sx32 (wz v) = wz (v - 2^32).
Proof.
  intros v Hv. unfold sx32. rewrite unsigned_lit by lia.
  replace (bv_swrap 32 v) with (v - 2^32); [reflexivity|].
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus. change (2 ^ Z.of_N 32) with 4294967296. change (4294967296 `div` 2) with 2147483648.
  Z.div_mod_to_equations. lia.
Qed.

Ltac kill_brh K := exfalso; zify_cond K; rewrite ?unsigned_lit, ?signed_wz, ?bv_swrap32_id in K by lia;
  try (change 18446744073709551615 with (Z.ones 64) in K; rewrite ?Z.land_ones in K by lia; change (Z.ones 64) with 18446744073709551615 in K); lia.

Section KIT.
Variables (L : dlay) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem).
Hypothesis CTX : slow_ctx L inp rest0 lo r me.

Lemma huff_epi : forall (dF : deflate_state) (code : Z), HKret L flush rest0 lo r F fc me (slow_post_gen r F fc L dF code inp rest0 lo me) code dF.
Proof using CTX.
  intros dF code. unfold HKret. intros until m'. intros (DR & DOUT & _ & [j0 FR] & STK & MU & WM & MI). unfold huff_frame in FR. unfold Z_HUFF_EPI.
  pose proof (slow_din L inp rest0 lo r me CTX m' MU) as DIN. unfold slow_W in MU.
  pose proof (sc_lo _ _ _ _ _ _ CTX) as LOsp. unfold Z_SLOW_STACK in LOsp.
  do 11 zs.
  release_frame FR STK (bv_unsigned (r_sp r)).
  apply evt_done. unfold slow_post_gen. do 14 eexists. exists m'.
  split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [exact MI|]. split; [exact STK|].
  split; [exact DR|]. split; [exact DIN| exact DOUT].
Qed.
End KIT.
