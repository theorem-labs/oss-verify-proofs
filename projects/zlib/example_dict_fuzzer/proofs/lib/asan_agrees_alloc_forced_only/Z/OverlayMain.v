(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs. *)
(* Modified by Theorem Labs, 2026-11: its module paths are now those of lib/asan_agrees_alloc_forced_only/. *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import RefDeflSafeZ.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import OverlayIface OverlayHuff1 OverlayTF OverlayLP OverlayBlock OverlayRows OverlayFacts OverlayTrees.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import OverlayDamage OverlayRowsOk.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import OverlayExcess OverlayLarge OverlayCert128 OverlayCert256 OverlayCert512 OverlayCert1024a OverlayCert1024b.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Theorem overlay_bound_128 (b : oblock) : oblock_ok b 128 -> vH b + vEX b <= 8 * 128 - 10.
Proof.
  intros OK.
  assert (F1 : 128 + 1 < fib (9 + 3)) by (vm_compute; reflexivity).
  assert (F2 : fib (9 + 3) <= fib 18) by (apply fib_mono; lia).
  assert (F3 : 128 + 1 < fib 18) by lia.
  pose proof (d1_range b 128 OK 9 ltac:(lia) F1 F2) as DR. pose proof (n1_range b 128 OK F3) as NR.
  assert (GO : forall prm T ys D, p_lbs prm = 128 -> p_LL prm = 9 -> p_blc prm = 18 -> p_rnum prm = 3 -> p_rden prm = 8 ->
            p_d1 prm = d1_of b -> p_n1 prm = n1_of b -> forallb tpl_okb T = true -> forallb vwfb (all_vars prm) = true ->
            lp_check (to_lp prm T) ys D = true -> vH b + vEX b <= 8 * 128 - 10).
  { intros prm T ys D E1 E2 E3 E4 E5 E6 E7 HT HV CH. refine (lp_bound b _ OK prm _ T ys D HT HV CH).
    constructor; rewrite ?E1, ?E2, ?E3, ?E4, ?E5, ?E6, ?E7; [reflexivity|split; [lia|exact F1]|reflexivity|reflexivity|reflexivity|reflexivity|exact dmg_cert_13]. }
  pose proof (d1_n1 b 128 OK) as DN. pose proof (n1_d1 b 128 OK F3) as ND.
  destruct (Z.eq_dec (n1_of b) 0) as [N0|N0]; [|destruct (Z.eq_dec (n1_of b) 1) as [N1|N1]; [|assert (N2 : n1_of b = 2) by lia]].
  - destruct (Z.eq_dec (d1_of b) 2) as [D|D2]; [exact (GO prm_128_2_0 T_128_2_0 Y_128_2_0 _ eq_refl eq_refl eq_refl eq_refl eq_refl (eq_sym D) (eq_sym N0) tpl_128_2_0 vwf_128_2_0 check_128_2_0)|].
    destruct (Z.eq_dec (d1_of b) 3) as [D|D3]; [exact (GO prm_128_3_0 T_128_3_0 Y_128_3_0 _ eq_refl eq_refl eq_refl eq_refl eq_refl (eq_sym D) (eq_sym N0) tpl_128_3_0 vwf_128_3_0 check_128_3_0)|].
    destruct (Z.eq_dec (d1_of b) 4) as [D|D4]; [exact (GO prm_128_4_0 T_128_4_0 Y_128_4_0 _ eq_refl eq_refl eq_refl eq_refl eq_refl (eq_sym D) (eq_sym N0) tpl_128_4_0 vwf_128_4_0 check_128_4_0)|].
    destruct (Z.eq_dec (d1_of b) 5) as [D|D5]; [exact (GO prm_128_5_0 T_128_5_0 Y_128_5_0 _ eq_refl eq_refl eq_refl eq_refl eq_refl (eq_sym D) (eq_sym N0) tpl_128_5_0 vwf_128_5_0 check_128_5_0)|].
    destruct (Z.eq_dec (d1_of b) 6) as [D|D6]; [exact (GO prm_128_6_0 T_128_6_0 Y_128_6_0 _ eq_refl eq_refl eq_refl eq_refl eq_refl (eq_sym D) (eq_sym N0) tpl_128_6_0 vwf_128_6_0 check_128_6_0)|].
    destruct (Z.eq_dec (d1_of b) 7) as [D|D7]; [exact (GO prm_128_7_0 T_128_7_0 Y_128_7_0 _ eq_refl eq_refl eq_refl eq_refl eq_refl (eq_sym D) (eq_sym N0) tpl_128_7_0 vwf_128_7_0 check_128_7_0)|].
    destruct (Z.eq_dec (d1_of b) 8) as [D|D8]; [exact (GO prm_128_8_0 T_128_8_0 Y_128_8_0 _ eq_refl eq_refl eq_refl eq_refl eq_refl (eq_sym D) (eq_sym N0) tpl_128_8_0 vwf_128_8_0 check_128_8_0)|].
    destruct (Z.eq_dec (d1_of b) 9) as [D|D9]; [exact (GO prm_128_9_0 T_128_9_0 Y_128_9_0 _ eq_refl eq_refl eq_refl eq_refl eq_refl (eq_sym D) (eq_sym N0) tpl_128_9_0 vwf_128_9_0 check_128_9_0)|].
    exfalso. pose proof (DN ltac:(lia)). lia.
  - destruct (Z.eq_dec (d1_of b) 1) as [D|D1]; [exact (GO prm_128_1_1 T_128_1_1 Y_128_1_1 _ eq_refl eq_refl eq_refl eq_refl eq_refl (eq_sym D) (eq_sym N1) tpl_128_1_1 vwf_128_1_1 check_128_1_1)|].
    destruct (Z.eq_dec (d1_of b) 2) as [D|D2]; [exact (GO prm_128_2_1 T_128_2_1 Y_128_2_1 _ eq_refl eq_refl eq_refl eq_refl eq_refl (eq_sym D) (eq_sym N1) tpl_128_2_1 vwf_128_2_1 check_128_2_1)|].
    destruct (Z.eq_dec (d1_of b) 3) as [D|D3]; [exact (GO prm_128_3_1 T_128_3_1 Y_128_3_1 _ eq_refl eq_refl eq_refl eq_refl eq_refl (eq_sym D) (eq_sym N1) tpl_128_3_1 vwf_128_3_1 check_128_3_1)|].
    destruct (Z.eq_dec (d1_of b) 4) as [D|D4]; [exact (GO prm_128_4_1 T_128_4_1 Y_128_4_1 _ eq_refl eq_refl eq_refl eq_refl eq_refl (eq_sym D) (eq_sym N1) tpl_128_4_1 vwf_128_4_1 check_128_4_1)|].
    destruct (Z.eq_dec (d1_of b) 5) as [D|D5]; [exact (GO prm_128_5_1 T_128_5_1 Y_128_5_1 _ eq_refl eq_refl eq_refl eq_refl eq_refl (eq_sym D) (eq_sym N1) tpl_128_5_1 vwf_128_5_1 check_128_5_1)|].
    destruct (Z.eq_dec (d1_of b) 6) as [D|D6]; [exact (GO prm_128_6_1 T_128_6_1 Y_128_6_1 _ eq_refl eq_refl eq_refl eq_refl eq_refl (eq_sym D) (eq_sym N1) tpl_128_6_1 vwf_128_6_1 check_128_6_1)|].
    destruct (Z.eq_dec (d1_of b) 7) as [D|D7]; [exact (GO prm_128_7_1 T_128_7_1 Y_128_7_1 _ eq_refl eq_refl eq_refl eq_refl eq_refl (eq_sym D) (eq_sym N1) tpl_128_7_1 vwf_128_7_1 check_128_7_1)|].
    destruct (Z.eq_dec (d1_of b) 8) as [D|D8]; [exact (GO prm_128_8_1 T_128_8_1 Y_128_8_1 _ eq_refl eq_refl eq_refl eq_refl eq_refl (eq_sym D) (eq_sym N1) tpl_128_8_1 vwf_128_8_1 check_128_8_1)|].
    destruct (Z.eq_dec (d1_of b) 9) as [D|D9]; [exact (GO prm_128_9_1 T_128_9_1 Y_128_9_1 _ eq_refl eq_refl eq_refl eq_refl eq_refl (eq_sym D) (eq_sym N1) tpl_128_9_1 vwf_128_9_1 check_128_9_1)|].
    exfalso. lia.
  - destruct (Z.eq_dec (d1_of b) 1) as [D|D1]; [exact (GO prm_128_1_2 T_128_1_2 Y_128_1_2 _ eq_refl eq_refl eq_refl eq_refl eq_refl (eq_sym D) (eq_sym N2) tpl_128_1_2 vwf_128_1_2 check_128_1_2)|].
    exfalso. pose proof (ND N2). lia.
Qed.

Theorem overlay_bound_256 (b : oblock) : oblock_ok b 256 -> vH b + vEX b <= 8 * 256 - 10.
Proof.
  intros OK.
  assert (F1 : 256 + 1 < fib (11 + 3)) by (vm_compute; reflexivity).
  assert (F2 : fib (11 + 3) <= fib 18) by (apply fib_mono; lia).
  assert (F3 : 256 + 1 < fib 18) by lia.
  pose proof (d1_range b 256 OK 11 ltac:(lia) F1 F2) as DR. pose proof (n1_range b 256 OK F3) as NR.
  assert (GO : forall prm T ys D, p_lbs prm = 256 -> p_LL prm = 11 -> p_blc prm = 18 -> p_rnum prm = 1 -> p_rden prm = 1 ->
            p_d1 prm = d1_of b -> p_n1 prm = n1_of b -> forallb tpl_okb T = true -> forallb vwfb (all_vars prm) = true ->
            lp_check (to_lp prm T) ys D = true -> vH b + vEX b <= 8 * 256 - 10).
  { intros prm T ys D E1 E2 E3 E4 E5 E6 E7 HT HV CH. refine (lp_bound b _ OK prm _ T ys D HT HV CH).
    constructor; rewrite ?E1, ?E2, ?E3, ?E4, ?E5, ?E6, ?E7; [reflexivity|split; [lia|exact F1]|reflexivity|reflexivity|reflexivity|reflexivity|exact dmg_cert_19]. }
  pose proof (d1_n1 b 256 OK) as DN. pose proof (n1_d1 b 256 OK F3) as ND.
  destruct (Z.eq_dec (n1_of b) 0) as [N0|N0]; [|destruct (Z.eq_dec (n1_of b) 1) as [N1|N1]; [|assert (N2 : n1_of b = 2) by lia]].
  - destruct (Z.eq_dec (d1_of b) 2) as [D|D2]; [exact (GO prm_256_2_0 T_256_2_0 Y_256_2_0 _ eq_refl eq_refl eq_refl eq_refl eq_refl (eq_sym D) (eq_sym N0) tpl_256_2_0 vwf_256_2_0 check_256_2_0)|].
    destruct (Z.eq_dec (d1_of b) 3) as [D|D3]; [exact (GO prm_256_3_0 T_256_3_0 Y_256_3_0 _ eq_refl eq_refl eq_refl eq_refl eq_refl (eq_sym D) (eq_sym N0) tpl_256_3_0 vwf_256_3_0 check_256_3_0)|].
    destruct (Z.eq_dec (d1_of b) 4) as [D|D4]; [exact (GO prm_256_4_0 T_256_4_0 Y_256_4_0 _ eq_refl eq_refl eq_refl eq_refl eq_refl (eq_sym D) (eq_sym N0) tpl_256_4_0 vwf_256_4_0 check_256_4_0)|].
    destruct (Z.eq_dec (d1_of b) 5) as [D|D5]; [exact (GO prm_256_5_0 T_256_5_0 Y_256_5_0 _ eq_refl eq_refl eq_refl eq_refl eq_refl (eq_sym D) (eq_sym N0) tpl_256_5_0 vwf_256_5_0 check_256_5_0)|].
    destruct (Z.eq_dec (d1_of b) 6) as [D|D6]; [exact (GO prm_256_6_0 T_256_6_0 Y_256_6_0 _ eq_refl eq_refl eq_refl eq_refl eq_refl (eq_sym D) (eq_sym N0) tpl_256_6_0 vwf_256_6_0 check_256_6_0)|].
    destruct (Z.eq_dec (d1_of b) 7) as [D|D7]; [exact (GO prm_256_7_0 T_256_7_0 Y_256_7_0 _ eq_refl eq_refl eq_refl eq_refl eq_refl (eq_sym D) (eq_sym N0) tpl_256_7_0 vwf_256_7_0 check_256_7_0)|].
    destruct (Z.eq_dec (d1_of b) 8) as [D|D8]; [exact (GO prm_256_8_0 T_256_8_0 Y_256_8_0 _ eq_refl eq_refl eq_refl eq_refl eq_refl (eq_sym D) (eq_sym N0) tpl_256_8_0 vwf_256_8_0 check_256_8_0)|].
    destruct (Z.eq_dec (d1_of b) 9) as [D|D9]; [exact (GO prm_256_9_0 T_256_9_0 Y_256_9_0 _ eq_refl eq_refl eq_refl eq_refl eq_refl (eq_sym D) (eq_sym N0) tpl_256_9_0 vwf_256_9_0 check_256_9_0)|].
    destruct (Z.eq_dec (d1_of b) 10) as [D|D10]; [exact (GO prm_256_10_0 T_256_10_0 Y_256_10_0 _ eq_refl eq_refl eq_refl eq_refl eq_refl (eq_sym D) (eq_sym N0) tpl_256_10_0 vwf_256_10_0 check_256_10_0)|].
    destruct (Z.eq_dec (d1_of b) 11) as [D|D11]; [exact (GO prm_256_11_0 T_256_11_0 Y_256_11_0 _ eq_refl eq_refl eq_refl eq_refl eq_refl (eq_sym D) (eq_sym N0) tpl_256_11_0 vwf_256_11_0 check_256_11_0)|].
    exfalso. pose proof (DN ltac:(lia)). lia.
  - destruct (Z.eq_dec (d1_of b) 1) as [D|D1]; [exact (GO prm_256_1_1 T_256_1_1 Y_256_1_1 _ eq_refl eq_refl eq_refl eq_refl eq_refl (eq_sym D) (eq_sym N1) tpl_256_1_1 vwf_256_1_1 check_256_1_1)|].
    destruct (Z.eq_dec (d1_of b) 2) as [D|D2]; [exact (GO prm_256_2_1 T_256_2_1 Y_256_2_1 _ eq_refl eq_refl eq_refl eq_refl eq_refl (eq_sym D) (eq_sym N1) tpl_256_2_1 vwf_256_2_1 check_256_2_1)|].
    destruct (Z.eq_dec (d1_of b) 3) as [D|D3]; [exact (GO prm_256_3_1 T_256_3_1 Y_256_3_1 _ eq_refl eq_refl eq_refl eq_refl eq_refl (eq_sym D) (eq_sym N1) tpl_256_3_1 vwf_256_3_1 check_256_3_1)|].
    destruct (Z.eq_dec (d1_of b) 4) as [D|D4]; [exact (GO prm_256_4_1 T_256_4_1 Y_256_4_1 _ eq_refl eq_refl eq_refl eq_refl eq_refl (eq_sym D) (eq_sym N1) tpl_256_4_1 vwf_256_4_1 check_256_4_1)|].
    destruct (Z.eq_dec (d1_of b) 5) as [D|D5]; [exact (GO prm_256_5_1 T_256_5_1 Y_256_5_1 _ eq_refl eq_refl eq_refl eq_refl eq_refl (eq_sym D) (eq_sym N1) tpl_256_5_1 vwf_256_5_1 check_256_5_1)|].
    destruct (Z.eq_dec (d1_of b) 6) as [D|D6]; [exact (GO prm_256_6_1 T_256_6_1 Y_256_6_1 _ eq_refl eq_refl eq_refl eq_refl eq_refl (eq_sym D) (eq_sym N1) tpl_256_6_1 vwf_256_6_1 check_256_6_1)|].
    destruct (Z.eq_dec (d1_of b) 7) as [D|D7]; [exact (GO prm_256_7_1 T_256_7_1 Y_256_7_1 _ eq_refl eq_refl eq_refl eq_refl eq_refl (eq_sym D) (eq_sym N1) tpl_256_7_1 vwf_256_7_1 check_256_7_1)|].
    destruct (Z.eq_dec (d1_of b) 8) as [D|D8]; [exact (GO prm_256_8_1 T_256_8_1 Y_256_8_1 _ eq_refl eq_refl eq_refl eq_refl eq_refl (eq_sym D) (eq_sym N1) tpl_256_8_1 vwf_256_8_1 check_256_8_1)|].
    destruct (Z.eq_dec (d1_of b) 9) as [D|D9]; [exact (GO prm_256_9_1 T_256_9_1 Y_256_9_1 _ eq_refl eq_refl eq_refl eq_refl eq_refl (eq_sym D) (eq_sym N1) tpl_256_9_1 vwf_256_9_1 check_256_9_1)|].
    destruct (Z.eq_dec (d1_of b) 10) as [D|D10]; [exact (GO prm_256_10_1 T_256_10_1 Y_256_10_1 _ eq_refl eq_refl eq_refl eq_refl eq_refl (eq_sym D) (eq_sym N1) tpl_256_10_1 vwf_256_10_1 check_256_10_1)|].
    destruct (Z.eq_dec (d1_of b) 11) as [D|D11]; [exact (GO prm_256_11_1 T_256_11_1 Y_256_11_1 _ eq_refl eq_refl eq_refl eq_refl eq_refl (eq_sym D) (eq_sym N1) tpl_256_11_1 vwf_256_11_1 check_256_11_1)|].
    exfalso. lia.
  - destruct (Z.eq_dec (d1_of b) 1) as [D|D1]; [exact (GO prm_256_1_2 T_256_1_2 Y_256_1_2 _ eq_refl eq_refl eq_refl eq_refl eq_refl (eq_sym D) (eq_sym N2) tpl_256_1_2 vwf_256_1_2 check_256_1_2)|].
    exfalso. pose proof (ND N2). lia.
Qed.

Theorem overlay_bound_512 (b : oblock) : oblock_ok b 512 -> vH b + vEX b <= 8 * 512 - 10.
Proof.
  intros OK.
  assert (F1 : 512 + 1 < fib (12 + 3)) by (vm_compute; reflexivity).
  assert (F2 : fib (12 + 3) <= fib 18) by (apply fib_mono; lia).
  assert (F3 : 512 + 1 < fib 18) by lia.
  pose proof (d1_range b 512 OK 12 ltac:(lia) F1 F2) as DR. pose proof (n1_range b 512 OK F3) as NR.
  assert (GO : forall prm T ys D, p_lbs prm = 512 -> p_LL prm = 12 -> p_blc prm = 18 -> p_rnum prm = 1 -> p_rden prm = 1 ->
            p_d1 prm = d1_of b -> p_n1 prm = n1_of b -> forallb tpl_okb T = true -> forallb vwfb (all_vars prm) = true ->
            lp_check (to_lp prm T) ys D = true -> vH b + vEX b <= 8 * 512 - 10).
  { intros prm T ys D E1 E2 E3 E4 E5 E6 E7 HT HV CH. refine (lp_bound b _ OK prm _ T ys D HT HV CH).
    constructor; rewrite ?E1, ?E2, ?E3, ?E4, ?E5, ?E6, ?E7; [reflexivity|split; [lia|exact F1]|reflexivity|reflexivity|reflexivity|reflexivity|exact dmg_cert_19]. }
  pose proof (d1_n1 b 512 OK) as DN. pose proof (n1_d1 b 512 OK F3) as ND.
  destruct (Z.eq_dec (n1_of b) 0) as [N0|N0]; [|destruct (Z.eq_dec (n1_of b) 1) as [N1|N1]; [|assert (N2 : n1_of b = 2) by lia]].
  - destruct (Z.eq_dec (d1_of b) 2) as [D|D2]; [exact (GO prm_512_2_0 T_512_2_0 Y_512_2_0 _ eq_refl eq_refl eq_refl eq_refl eq_refl (eq_sym D) (eq_sym N0) tpl_512_2_0 vwf_512_2_0 check_512_2_0)|].
    destruct (Z.eq_dec (d1_of b) 3) as [D|D3]; [exact (GO prm_512_3_0 T_512_3_0 Y_512_3_0 _ eq_refl eq_refl eq_refl eq_refl eq_refl (eq_sym D) (eq_sym N0) tpl_512_3_0 vwf_512_3_0 check_512_3_0)|].
    destruct (Z.eq_dec (d1_of b) 4) as [D|D4]; [exact (GO prm_512_4_0 T_512_4_0 Y_512_4_0 _ eq_refl eq_refl eq_refl eq_refl eq_refl (eq_sym D) (eq_sym N0) tpl_512_4_0 vwf_512_4_0 check_512_4_0)|].
    destruct (Z.eq_dec (d1_of b) 5) as [D|D5]; [exact (GO prm_512_5_0 T_512_5_0 Y_512_5_0 _ eq_refl eq_refl eq_refl eq_refl eq_refl (eq_sym D) (eq_sym N0) tpl_512_5_0 vwf_512_5_0 check_512_5_0)|].
    destruct (Z.eq_dec (d1_of b) 6) as [D|D6]; [exact (GO prm_512_6_0 T_512_6_0 Y_512_6_0 _ eq_refl eq_refl eq_refl eq_refl eq_refl (eq_sym D) (eq_sym N0) tpl_512_6_0 vwf_512_6_0 check_512_6_0)|].
    destruct (Z.eq_dec (d1_of b) 7) as [D|D7]; [exact (GO prm_512_7_0 T_512_7_0 Y_512_7_0 _ eq_refl eq_refl eq_refl eq_refl eq_refl (eq_sym D) (eq_sym N0) tpl_512_7_0 vwf_512_7_0 check_512_7_0)|].
    destruct (Z.eq_dec (d1_of b) 8) as [D|D8]; [exact (GO prm_512_8_0 T_512_8_0 Y_512_8_0 _ eq_refl eq_refl eq_refl eq_refl eq_refl (eq_sym D) (eq_sym N0) tpl_512_8_0 vwf_512_8_0 check_512_8_0)|].
    destruct (Z.eq_dec (d1_of b) 9) as [D|D9]; [exact (GO prm_512_9_0 T_512_9_0 Y_512_9_0 _ eq_refl eq_refl eq_refl eq_refl eq_refl (eq_sym D) (eq_sym N0) tpl_512_9_0 vwf_512_9_0 check_512_9_0)|].
    destruct (Z.eq_dec (d1_of b) 10) as [D|D10]; [exact (GO prm_512_10_0 T_512_10_0 Y_512_10_0 _ eq_refl eq_refl eq_refl eq_refl eq_refl (eq_sym D) (eq_sym N0) tpl_512_10_0 vwf_512_10_0 check_512_10_0)|].
    destruct (Z.eq_dec (d1_of b) 11) as [D|D11]; [exact (GO prm_512_11_0 T_512_11_0 Y_512_11_0 _ eq_refl eq_refl eq_refl eq_refl eq_refl (eq_sym D) (eq_sym N0) tpl_512_11_0 vwf_512_11_0 check_512_11_0)|].
    destruct (Z.eq_dec (d1_of b) 12) as [D|D12]; [exact (GO prm_512_12_0 T_512_12_0 Y_512_12_0 _ eq_refl eq_refl eq_refl eq_refl eq_refl (eq_sym D) (eq_sym N0) tpl_512_12_0 vwf_512_12_0 check_512_12_0)|].
    exfalso. pose proof (DN ltac:(lia)). lia.
  - destruct (Z.eq_dec (d1_of b) 1) as [D|D1]; [exact (GO prm_512_1_1 T_512_1_1 Y_512_1_1 _ eq_refl eq_refl eq_refl eq_refl eq_refl (eq_sym D) (eq_sym N1) tpl_512_1_1 vwf_512_1_1 check_512_1_1)|].
    destruct (Z.eq_dec (d1_of b) 2) as [D|D2]; [exact (GO prm_512_2_1 T_512_2_1 Y_512_2_1 _ eq_refl eq_refl eq_refl eq_refl eq_refl (eq_sym D) (eq_sym N1) tpl_512_2_1 vwf_512_2_1 check_512_2_1)|].
    destruct (Z.eq_dec (d1_of b) 3) as [D|D3]; [exact (GO prm_512_3_1 T_512_3_1 Y_512_3_1 _ eq_refl eq_refl eq_refl eq_refl eq_refl (eq_sym D) (eq_sym N1) tpl_512_3_1 vwf_512_3_1 check_512_3_1)|].
    destruct (Z.eq_dec (d1_of b) 4) as [D|D4]; [exact (GO prm_512_4_1 T_512_4_1 Y_512_4_1 _ eq_refl eq_refl eq_refl eq_refl eq_refl (eq_sym D) (eq_sym N1) tpl_512_4_1 vwf_512_4_1 check_512_4_1)|].
    destruct (Z.eq_dec (d1_of b) 5) as [D|D5]; [exact (GO prm_512_5_1 T_512_5_1 Y_512_5_1 _ eq_refl eq_refl eq_refl eq_refl eq_refl (eq_sym D) (eq_sym N1) tpl_512_5_1 vwf_512_5_1 check_512_5_1)|].
    destruct (Z.eq_dec (d1_of b) 6) as [D|D6]; [exact (GO prm_512_6_1 T_512_6_1 Y_512_6_1 _ eq_refl eq_refl eq_refl eq_refl eq_refl (eq_sym D) (eq_sym N1) tpl_512_6_1 vwf_512_6_1 check_512_6_1)|].
    destruct (Z.eq_dec (d1_of b) 7) as [D|D7]; [exact (GO prm_512_7_1 T_512_7_1 Y_512_7_1 _ eq_refl eq_refl eq_refl eq_refl eq_refl (eq_sym D) (eq_sym N1) tpl_512_7_1 vwf_512_7_1 check_512_7_1)|].
    destruct (Z.eq_dec (d1_of b) 8) as [D|D8]; [exact (GO prm_512_8_1 T_512_8_1 Y_512_8_1 _ eq_refl eq_refl eq_refl eq_refl eq_refl (eq_sym D) (eq_sym N1) tpl_512_8_1 vwf_512_8_1 check_512_8_1)|].
    destruct (Z.eq_dec (d1_of b) 9) as [D|D9]; [exact (GO prm_512_9_1 T_512_9_1 Y_512_9_1 _ eq_refl eq_refl eq_refl eq_refl eq_refl (eq_sym D) (eq_sym N1) tpl_512_9_1 vwf_512_9_1 check_512_9_1)|].
    destruct (Z.eq_dec (d1_of b) 10) as [D|D10]; [exact (GO prm_512_10_1 T_512_10_1 Y_512_10_1 _ eq_refl eq_refl eq_refl eq_refl eq_refl (eq_sym D) (eq_sym N1) tpl_512_10_1 vwf_512_10_1 check_512_10_1)|].
    destruct (Z.eq_dec (d1_of b) 11) as [D|D11]; [exact (GO prm_512_11_1 T_512_11_1 Y_512_11_1 _ eq_refl eq_refl eq_refl eq_refl eq_refl (eq_sym D) (eq_sym N1) tpl_512_11_1 vwf_512_11_1 check_512_11_1)|].
    destruct (Z.eq_dec (d1_of b) 12) as [D|D12]; [exact (GO prm_512_12_1 T_512_12_1 Y_512_12_1 _ eq_refl eq_refl eq_refl eq_refl eq_refl (eq_sym D) (eq_sym N1) tpl_512_12_1 vwf_512_12_1 check_512_12_1)|].
    exfalso. lia.
  - destruct (Z.eq_dec (d1_of b) 1) as [D|D1]; [exact (GO prm_512_1_2 T_512_1_2 Y_512_1_2 _ eq_refl eq_refl eq_refl eq_refl eq_refl (eq_sym D) (eq_sym N2) tpl_512_1_2 vwf_512_1_2 check_512_1_2)|].
    exfalso. pose proof (ND N2). lia.
Qed.

Theorem overlay_bound_1024 (b : oblock) : oblock_ok b 1024 -> vH b + vEX b <= 8 * 1024 - 10.
Proof.
  intros OK.
  assert (F1 : 1024 + 1 < fib (14 + 3)) by (vm_compute; reflexivity).
  assert (F2 : fib (14 + 3) <= fib 18) by (apply fib_mono; lia).
  assert (F3 : 1024 + 1 < fib 18) by lia.
  pose proof (d1_range b 1024 OK 14 ltac:(lia) F1 F2) as DR. pose proof (n1_range b 1024 OK F3) as NR.
  assert (GO : forall prm T ys D, p_lbs prm = 1024 -> p_LL prm = 14 -> p_blc prm = 18 -> p_rnum prm = 1 -> p_rden prm = 1 ->
            p_d1 prm = d1_of b -> p_n1 prm = n1_of b -> forallb tpl_okb T = true -> forallb vwfb (all_vars prm) = true ->
            lp_check (to_lp prm T) ys D = true -> vH b + vEX b <= 8 * 1024 - 10).
  { intros prm T ys D E1 E2 E3 E4 E5 E6 E7 HT HV CH. refine (lp_bound b _ OK prm _ T ys D HT HV CH).
    constructor; rewrite ?E1, ?E2, ?E3, ?E4, ?E5, ?E6, ?E7; [reflexivity|split; [lia|exact F1]|reflexivity|reflexivity|reflexivity|reflexivity|exact dmg_cert_19]. }
  pose proof (d1_n1 b 1024 OK) as DN. pose proof (n1_d1 b 1024 OK F3) as ND.
  destruct (Z.eq_dec (n1_of b) 0) as [N0|N0]; [|destruct (Z.eq_dec (n1_of b) 1) as [N1|N1]; [|assert (N2 : n1_of b = 2) by lia]].
  - destruct (Z.eq_dec (d1_of b) 2) as [D|D2]; [exact (GO prm_1024_2_0 T_1024_2_0 Y_1024_2_0 _ eq_refl eq_refl eq_refl eq_refl eq_refl (eq_sym D) (eq_sym N0) tpl_1024_2_0 vwf_1024_2_0 check_1024_2_0)|].
    destruct (Z.eq_dec (d1_of b) 3) as [D|D3]; [exact (GO prm_1024_3_0 T_1024_3_0 Y_1024_3_0 _ eq_refl eq_refl eq_refl eq_refl eq_refl (eq_sym D) (eq_sym N0) tpl_1024_3_0 vwf_1024_3_0 check_1024_3_0)|].
    destruct (Z.eq_dec (d1_of b) 4) as [D|D4]; [exact (GO prm_1024_4_0 T_1024_4_0 Y_1024_4_0 _ eq_refl eq_refl eq_refl eq_refl eq_refl (eq_sym D) (eq_sym N0) tpl_1024_4_0 vwf_1024_4_0 check_1024_4_0)|].
    destruct (Z.eq_dec (d1_of b) 5) as [D|D5]; [exact (GO prm_1024_5_0 T_1024_5_0 Y_1024_5_0 _ eq_refl eq_refl eq_refl eq_refl eq_refl (eq_sym D) (eq_sym N0) tpl_1024_5_0 vwf_1024_5_0 check_1024_5_0)|].
    destruct (Z.eq_dec (d1_of b) 6) as [D|D6]; [exact (GO prm_1024_6_0 T_1024_6_0 Y_1024_6_0 _ eq_refl eq_refl eq_refl eq_refl eq_refl (eq_sym D) (eq_sym N0) tpl_1024_6_0 vwf_1024_6_0 check_1024_6_0)|].
    destruct (Z.eq_dec (d1_of b) 7) as [D|D7]; [exact (GO prm_1024_7_0 T_1024_7_0 Y_1024_7_0 _ eq_refl eq_refl eq_refl eq_refl eq_refl (eq_sym D) (eq_sym N0) tpl_1024_7_0 vwf_1024_7_0 check_1024_7_0)|].
    destruct (Z.eq_dec (d1_of b) 8) as [D|D8]; [exact (GO prm_1024_8_0 T_1024_8_0 Y_1024_8_0 _ eq_refl eq_refl eq_refl eq_refl eq_refl (eq_sym D) (eq_sym N0) tpl_1024_8_0 vwf_1024_8_0 check_1024_8_0)|].
    destruct (Z.eq_dec (d1_of b) 9) as [D|D9]; [exact (GO prm_1024_9_0 T_1024_9_0 Y_1024_9_0 _ eq_refl eq_refl eq_refl eq_refl eq_refl (eq_sym D) (eq_sym N0) tpl_1024_9_0 vwf_1024_9_0 check_1024_9_0)|].
    destruct (Z.eq_dec (d1_of b) 10) as [D|D10]; [exact (GO prm_1024_10_0 T_1024_10_0 Y_1024_10_0 _ eq_refl eq_refl eq_refl eq_refl eq_refl (eq_sym D) (eq_sym N0) tpl_1024_10_0 vwf_1024_10_0 check_1024_10_0)|].
    destruct (Z.eq_dec (d1_of b) 11) as [D|D11]; [exact (GO prm_1024_11_0 T_1024_11_0 Y_1024_11_0 _ eq_refl eq_refl eq_refl eq_refl eq_refl (eq_sym D) (eq_sym N0) tpl_1024_11_0 vwf_1024_11_0 check_1024_11_0)|].
    destruct (Z.eq_dec (d1_of b) 12) as [D|D12]; [exact (GO prm_1024_12_0 T_1024_12_0 Y_1024_12_0 _ eq_refl eq_refl eq_refl eq_refl eq_refl (eq_sym D) (eq_sym N0) tpl_1024_12_0 vwf_1024_12_0 check_1024_12_0)|].
    destruct (Z.eq_dec (d1_of b) 13) as [D|D13]; [exact (GO prm_1024_13_0 T_1024_13_0 Y_1024_13_0 _ eq_refl eq_refl eq_refl eq_refl eq_refl (eq_sym D) (eq_sym N0) tpl_1024_13_0 vwf_1024_13_0 check_1024_13_0)|].
    destruct (Z.eq_dec (d1_of b) 14) as [D|D14]; [exact (GO prm_1024_14_0 T_1024_14_0 Y_1024_14_0 _ eq_refl eq_refl eq_refl eq_refl eq_refl (eq_sym D) (eq_sym N0) tpl_1024_14_0 vwf_1024_14_0 check_1024_14_0)|].
    exfalso. pose proof (DN ltac:(lia)). lia.
  - destruct (Z.eq_dec (d1_of b) 1) as [D|D1]; [exact (GO prm_1024_1_1 T_1024_1_1 Y_1024_1_1 _ eq_refl eq_refl eq_refl eq_refl eq_refl (eq_sym D) (eq_sym N1) tpl_1024_1_1 vwf_1024_1_1 check_1024_1_1)|].
    destruct (Z.eq_dec (d1_of b) 2) as [D|D2]; [exact (GO prm_1024_2_1 T_1024_2_1 Y_1024_2_1 _ eq_refl eq_refl eq_refl eq_refl eq_refl (eq_sym D) (eq_sym N1) tpl_1024_2_1 vwf_1024_2_1 check_1024_2_1)|].
    destruct (Z.eq_dec (d1_of b) 3) as [D|D3]; [exact (GO prm_1024_3_1 T_1024_3_1 Y_1024_3_1 _ eq_refl eq_refl eq_refl eq_refl eq_refl (eq_sym D) (eq_sym N1) tpl_1024_3_1 vwf_1024_3_1 check_1024_3_1)|].
    destruct (Z.eq_dec (d1_of b) 4) as [D|D4]; [exact (GO prm_1024_4_1 T_1024_4_1 Y_1024_4_1 _ eq_refl eq_refl eq_refl eq_refl eq_refl (eq_sym D) (eq_sym N1) tpl_1024_4_1 vwf_1024_4_1 check_1024_4_1)|].
    destruct (Z.eq_dec (d1_of b) 5) as [D|D5]; [exact (GO prm_1024_5_1 T_1024_5_1 Y_1024_5_1 _ eq_refl eq_refl eq_refl eq_refl eq_refl (eq_sym D) (eq_sym N1) tpl_1024_5_1 vwf_1024_5_1 check_1024_5_1)|].
    destruct (Z.eq_dec (d1_of b) 6) as [D|D6]; [exact (GO prm_1024_6_1 T_1024_6_1 Y_1024_6_1 _ eq_refl eq_refl eq_refl eq_refl eq_refl (eq_sym D) (eq_sym N1) tpl_1024_6_1 vwf_1024_6_1 check_1024_6_1)|].
    destruct (Z.eq_dec (d1_of b) 7) as [D|D7]; [exact (GO prm_1024_7_1 T_1024_7_1 Y_1024_7_1 _ eq_refl eq_refl eq_refl eq_refl eq_refl (eq_sym D) (eq_sym N1) tpl_1024_7_1 vwf_1024_7_1 check_1024_7_1)|].
    destruct (Z.eq_dec (d1_of b) 8) as [D|D8]; [exact (GO prm_1024_8_1 T_1024_8_1 Y_1024_8_1 _ eq_refl eq_refl eq_refl eq_refl eq_refl (eq_sym D) (eq_sym N1) tpl_1024_8_1 vwf_1024_8_1 check_1024_8_1)|].
    destruct (Z.eq_dec (d1_of b) 9) as [D|D9]; [exact (GO prm_1024_9_1 T_1024_9_1 Y_1024_9_1 _ eq_refl eq_refl eq_refl eq_refl eq_refl (eq_sym D) (eq_sym N1) tpl_1024_9_1 vwf_1024_9_1 check_1024_9_1)|].
    destruct (Z.eq_dec (d1_of b) 10) as [D|D10]; [exact (GO prm_1024_10_1 T_1024_10_1 Y_1024_10_1 _ eq_refl eq_refl eq_refl eq_refl eq_refl (eq_sym D) (eq_sym N1) tpl_1024_10_1 vwf_1024_10_1 check_1024_10_1)|].
    destruct (Z.eq_dec (d1_of b) 11) as [D|D11]; [exact (GO prm_1024_11_1 T_1024_11_1 Y_1024_11_1 _ eq_refl eq_refl eq_refl eq_refl eq_refl (eq_sym D) (eq_sym N1) tpl_1024_11_1 vwf_1024_11_1 check_1024_11_1)|].
    destruct (Z.eq_dec (d1_of b) 12) as [D|D12]; [exact (GO prm_1024_12_1 T_1024_12_1 Y_1024_12_1 _ eq_refl eq_refl eq_refl eq_refl eq_refl (eq_sym D) (eq_sym N1) tpl_1024_12_1 vwf_1024_12_1 check_1024_12_1)|].
    destruct (Z.eq_dec (d1_of b) 13) as [D|D13]; [exact (GO prm_1024_13_1 T_1024_13_1 Y_1024_13_1 _ eq_refl eq_refl eq_refl eq_refl eq_refl (eq_sym D) (eq_sym N1) tpl_1024_13_1 vwf_1024_13_1 check_1024_13_1)|].
    destruct (Z.eq_dec (d1_of b) 14) as [D|D14]; [exact (GO prm_1024_14_1 T_1024_14_1 Y_1024_14_1 _ eq_refl eq_refl eq_refl eq_refl eq_refl (eq_sym D) (eq_sym N1) tpl_1024_14_1 vwf_1024_14_1 check_1024_14_1)|].
    exfalso. lia.
  - destruct (Z.eq_dec (d1_of b) 1) as [D|D1]; [exact (GO prm_1024_1_2 T_1024_1_2 Y_1024_1_2 _ eq_refl eq_refl eq_refl eq_refl eq_refl (eq_sym D) (eq_sym N2) tpl_1024_1_2 vwf_1024_1_2 check_1024_1_2)|].
    exfalso. pose proof (ND N2). lia.
Qed.

Theorem overlay_bound : forall (b : oblock) (lbs : Z),
  oblock_ok b lbs -> In lbs [128; 256; 512; 1024; 2048; 4096; 8192; 16384; 32768] ->
  ob_Hc1 b + vEX b <= 8 * lbs - 10.
Proof.
  intros b lbs OK IN. change (ob_Hc1 b) with (vH b).
  destruct IN as [<-|[<-|[<-|[<-|IN]]]];
    [exact (overlay_bound_128 b OK)|exact (overlay_bound_256 b OK)|exact (overlay_bound_512 b OK)|exact (overlay_bound_1024 b OK)|].
  apply (overlay_bound_large b lbs OK). cbn in IN. lia.
Qed.

