(* reloc-zl14c 2a9d62165686c58c0c992908620da9a7 *)
(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.plain_halts_any_exit.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.plain_halts_any_exit.P Require Import Z_kit Z_dview Zp_drep Zp_dkit Zp_trees_iface Zp_defl_iface.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Zp_slow_model.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.plain_halts_any_exit.P Require Import Zp_slow_kit.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Z_lmatch_model.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.plain_halts_any_exit.P Require Import Zgp_fast_kit Zgp_defl_iface3 Zgp_huff_kit Zgp_rle_kit.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Zgp_rle_model.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.plain_halts_any_exit.P Require Import Zgp_rle_fill Zgp_rle_run0 Zgp_rle_dist.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk FillWinModel RefDeflFast1 RefDeflFastM RefDeflFast2 RefDeflFast3 RefDeflFast6 DeflateSafe RefDeflSafeL4.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Section RSCAN.
Variables (L : dlay) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem).
Hypothesis CTX : slow_ctx L inp rest0 lo r me.

Definition scanR (X0 : deflate_state) (y1 y5 y6 y7 y18 y19 y26 y28 y29 y30 y31 : word) (x12 x13 x15 x16 x17 : word) : bvmap 5 word :=
  rleR L flush r y1 y5 y6 y7 (wz (ds_strstart X0)) (wz (ds_lookahead X0)) x12 x13 (wz (arr_get (ds_window X0) (ds_strstart X0 - 1))) x15 x16 x17
       y18 y19 y26 y28 y29 y30 y31.

Ltac rle_cmp Hwb Gwin X0 i k :=
  pose proof (Hwb (ds_strstart X0 + i + k) ltac:(lia));
  ld8 Gwin (ds_window X0) (2 * dl_ws L) (dl_Aw L) (ds_strstart X0 + i + k) ltac:(assumption).

Ltac rle_mis HCL HNC LEN X0 ptr lenv flip :=
  rewrite ?swrap32_mod64 by lia;
  replace (wz (ptr - (dl_Aw L + ds_strstart X0 + 258) + 258)) with (wz lenv) by (f_equal; lia);
  rewrite <- LEN;
  zs; let KB := fresh "KB" in if_cases KB;
  [ zify_cond KB; rewrite ?unsigned_lit in KB by lia;
    lazymatch flip with false => apply HCL; lia | true => apply HNC; lia end
  | zify_cond KB; rewrite ?unsigned_lit in KB by lia;
    lazymatch flip with false => zs; apply HNC; lia | true => apply HCL; lia end ].

Ltac enum_t t :=
  first [ assumption
        | let C := fresh "C" in
          first [ assert (C : t = 1) by lia
                | assert (C : t = 1 \/ t = 2) by lia
                | assert (C : t = 1 \/ t = 2 \/ t = 3) by lia
                | assert (C : t = 1 \/ t = 2 \/ t = 3 \/ t = 4) by lia
                | assert (C : t = 1 \/ t = 2 \/ t = 3 \/ t = 4 \/ t = 5) by lia
                | assert (C : t = 1 \/ t = 2 \/ t = 3 \/ t = 4 \/ t = 5 \/ t = 6) by lia
                | assert (C : t = 1 \/ t = 2 \/ t = 3 \/ t = 4 \/ t = 5 \/ t = 6 \/ t = 7) by lia
                | assert (C : t = 1 \/ t = 2 \/ t = 3 \/ t = 4 \/ t = 5 \/ t = 6 \/ t = 7 \/ t = 8) by lia ];
          repeat (destruct C as [C|C]; [subst t; assumption|]); subst t; assumption ].

Lemma rle_inner : forall (Q : machine_state -> Prop) (X0 : deflate_state) (y1 y5 y6 y7 y18 y19 y26 y28 y29 y30 y31 : word) (m : mem),
  (forall j, 0 <= j < 2 * dl_ws L -> 0 <= arr_get (ds_window X0) j < 256) ->
  0 < ds_strstart X0 -> ds_strstart X0 + 258 < 2 * dl_ws L -> 3 <= ds_lookahead X0 <= 2 * dl_ws L ->
  512 <= dl_ws L <= 32768 -> 0 < dl_Aw L -> dl_Aw L + 2 * dl_ws L < 2^62 ->
  u8arr psegs m (dl_Aw L) (av8 (ds_window X0) (2 * dl_ws L)) ->
  (forall v13 v15 v16 v17, ds_lookahead X0 <= rl_len (ds_window X0) (ds_strstart X0) ->
     evt psegs Q (MS (scanR X0 y1 y5 y6 y7 y18 y19 y26 y28 y29 y30 y31 (wz (rl_len (ds_window X0) (ds_strstart X0))) v13 v15 v16 v17)
                     F (wz 0x19138) fc None m (seg_rom psegs))) ->
  (forall v13 v15 v16 v17, rl_len (ds_window X0) (ds_strstart X0) < ds_lookahead X0 ->
     evt psegs Q (MS (scanR X0 y1 y5 y6 y7 y18 y19 y26 y28 y29 y30 y31 (wz (rl_len (ds_window X0) (ds_strstart X0))) v13 v15 v16 v17)
                     F (wz 0x1913c) fc None m (seg_rom psegs))) ->
  forall (n : nat) (i : Z) (v16 v17 : word), (1 <= n <= 32)%nat -> i = 8 * (32 - Z.of_nat n) ->
  rle_cmp_loop (S n) (ds_window X0) (arr_get (ds_window X0) (ds_strstart X0 - 1)) (ds_strstart X0 + 2 + i) (ds_strstart X0 + 258)
    = rl_len (ds_window X0) (ds_strstart X0) + ds_strstart X0 ->
  evt psegs Q (MS (scanR X0 y1 y5 y6 y7 y18 y19 y26 y28 y29 y30 y31
                     (wz (dl_Aw L + ds_strstart X0 + 258)) (wz (dl_Aw L + ds_strstart X0)) (wz i) v16 v17)
                  F (wz 0x18f08) fc None m (seg_rom psegs)).
Proof using.
  intros Q X0 y1 y5 y6 y7 y18 y19 y26 y28 y29 y30 y31 m Hwb Hss0 Hss Hla Rws0 RAw0 RAw Gwin HCL HNC.
  induction n as [|n IH]; intros i v16 v17 Hn Hi RES; [lia|].
  pose proof (rl_len_bound (ds_window X0) (ds_strstart X0)) as LB.
  pose proof (Hwb (ds_strstart X0 - 1) ltac:(lia)) as Rpv.
  set (pv := arr_get (ds_window X0) (ds_strstart X0 - 1)) in *.
  unfold scanR, rleR in *.
  zs.
  rle_cmp Hwb Gwin X0 i 3. zs. if_cases K1; zify_cond K1; rewrite ?unsigned_lit in K1 by lia.
  { assert (LEN : rl_len (ds_window X0) (ds_strstart X0) = i + 3).
    { rewrite (rcmp_round_mis _ _ _ _ _ 1%nat) in RES; [change (Z.of_nat 1) with 1 in RES; lia| lia| change (Z.of_nat 1) with 1; intros t Ht; lia|].
      change (Z.of_nat 1) with 1. replace (ds_strstart X0 + 2 + i + 1) with (ds_strstart X0 + i + 3) by lia. subst pv. congruence. }
    do 3 zs. rle_mis HCL HNC LEN X0 (dl_Aw L + ds_strstart X0 + i + 3) (i + 3) false. }
  assert (E1 : arr_get (ds_window X0) (ds_strstart X0 + 2 + i + 1) = pv)
    by (replace (ds_strstart X0 + 2 + i + 1) with (ds_strstart X0 + i + 3) by lia; subst pv; congruence).
  rle_cmp Hwb Gwin X0 i 4. zs. if_cases K2; zify_cond K2; rewrite ?unsigned_lit in K2 by lia.
  { assert (LEN : rl_len (ds_window X0) (ds_strstart X0) = i + 4).
    { rewrite (rcmp_round_mis _ _ _ _ _ 2%nat) in RES; [change (Z.of_nat 2) with 2 in RES; lia| lia| change (Z.of_nat 2) with 2; intros t Ht; enum_t t|].
      change (Z.of_nat 2) with 2. replace (ds_strstart X0 + 2 + i + 2) with (ds_strstart X0 + i + 4) by lia. subst pv. congruence. }
    do 3 zs. rle_mis HCL HNC LEN X0 (dl_Aw L + ds_strstart X0 + i + 4) (i + 4) false. }
  assert (E2 : arr_get (ds_window X0) (ds_strstart X0 + 2 + i + 2) = pv)
    by (replace (ds_strstart X0 + 2 + i + 2) with (ds_strstart X0 + i + 4) by lia; subst pv; congruence).
  rle_cmp Hwb Gwin X0 i 5. zs. if_cases K3; zify_cond K3; rewrite ?unsigned_lit in K3 by lia.
  { assert (LEN : rl_len (ds_window X0) (ds_strstart X0) = i + 5).
    { rewrite (rcmp_round_mis _ _ _ _ _ 3%nat) in RES; [change (Z.of_nat 3) with 3 in RES; lia| lia| change (Z.of_nat 3) with 3; intros t Ht; enum_t t|].
      change (Z.of_nat 3) with 3. replace (ds_strstart X0 + 2 + i + 3) with (ds_strstart X0 + i + 5) by lia. subst pv. congruence. }
    do 3 zs. rle_mis HCL HNC LEN X0 (dl_Aw L + ds_strstart X0 + i + 5) (i + 5) false. }
  assert (E3 : arr_get (ds_window X0) (ds_strstart X0 + 2 + i + 3) = pv)
    by (replace (ds_strstart X0 + 2 + i + 3) with (ds_strstart X0 + i + 5) by lia; subst pv; congruence).
  rle_cmp Hwb Gwin X0 i 6. zs. if_cases K4; zify_cond K4; rewrite ?unsigned_lit in K4 by lia.
  { assert (LEN : rl_len (ds_window X0) (ds_strstart X0) = i + 6).
    { rewrite (rcmp_round_mis _ _ _ _ _ 4%nat) in RES; [change (Z.of_nat 4) with 4 in RES; lia| lia| change (Z.of_nat 4) with 4; intros t Ht; enum_t t|].
      change (Z.of_nat 4) with 4. replace (ds_strstart X0 + 2 + i + 4) with (ds_strstart X0 + i + 6) by lia. subst pv. congruence. }
    do 3 zs. rle_mis HCL HNC LEN X0 (dl_Aw L + ds_strstart X0 + i + 6) (i + 6) false. }
  assert (E4 : arr_get (ds_window X0) (ds_strstart X0 + 2 + i + 4) = pv)
    by (replace (ds_strstart X0 + 2 + i + 4) with (ds_strstart X0 + i + 6) by lia; subst pv; congruence).
  rle_cmp Hwb Gwin X0 i 7. zs. if_cases K5; zify_cond K5; rewrite ?unsigned_lit in K5 by lia.
  { assert (LEN : rl_len (ds_window X0) (ds_strstart X0) = i + 7).
    { rewrite (rcmp_round_mis _ _ _ _ _ 5%nat) in RES; [change (Z.of_nat 5) with 5 in RES; lia| lia| change (Z.of_nat 5) with 5; intros t Ht; enum_t t|].
      change (Z.of_nat 5) with 5. replace (ds_strstart X0 + 2 + i + 5) with (ds_strstart X0 + i + 7) by lia. subst pv. congruence. }
    do 3 zs. rle_mis HCL HNC LEN X0 (dl_Aw L + ds_strstart X0 + i + 7) (i + 7) false. }
  assert (E5 : arr_get (ds_window X0) (ds_strstart X0 + 2 + i + 5) = pv)
    by (replace (ds_strstart X0 + 2 + i + 5) with (ds_strstart X0 + i + 7) by lia; subst pv; congruence).
  rle_cmp Hwb Gwin X0 i 8. zs. if_cases K6; zify_cond K6; rewrite ?unsigned_lit in K6 by lia.
  { assert (LEN : rl_len (ds_window X0) (ds_strstart X0) = i + 8).
    { rewrite (rcmp_round_mis _ _ _ _ _ 6%nat) in RES; [change (Z.of_nat 6) with 6 in RES; lia| lia| change (Z.of_nat 6) with 6; intros t Ht; enum_t t|].
      change (Z.of_nat 6) with 6. replace (ds_strstart X0 + 2 + i + 6) with (ds_strstart X0 + i + 8) by lia. subst pv. congruence. }
    do 3 zs. rle_mis HCL HNC LEN X0 (dl_Aw L + ds_strstart X0 + i + 8) (i + 8) true. }
  assert (E6 : arr_get (ds_window X0) (ds_strstart X0 + 2 + i + 6) = pv)
    by (replace (ds_strstart X0 + 2 + i + 6) with (ds_strstart X0 + i + 8) by lia; subst pv; congruence).
  rle_cmp Hwb Gwin X0 i 9. zs. if_cases K7; zify_cond K7; rewrite ?unsigned_lit in K7 by lia.
  { assert (LEN : rl_len (ds_window X0) (ds_strstart X0) = i + 9).
    { rewrite (rcmp_round_mis _ _ _ _ _ 7%nat) in RES; [change (Z.of_nat 7) with 7 in RES; lia| lia| change (Z.of_nat 7) with 7; intros t Ht; enum_t t|].
      change (Z.of_nat 7) with 7. replace (ds_strstart X0 + 2 + i + 7) with (ds_strstart X0 + i + 9) by lia. subst pv. congruence. }
    do 3 zs. rle_mis HCL HNC LEN X0 (dl_Aw L + ds_strstart X0 + i + 9) (i + 9) false. }
  assert (E7 : arr_get (ds_window X0) (ds_strstart X0 + 2 + i + 7) = pv)
    by (replace (ds_strstart X0 + 2 + i + 7) with (ds_strstart X0 + i + 9) by lia; subst pv; congruence).
  rle_cmp Hwb Gwin X0 i 10. zs.   zs. if_cases K8; zify_cond K8; rewrite ?unsigned_lit in K8 by lia.
  { assert (LEN : rl_len (ds_window X0) (ds_strstart X0) = i + 10).
    { rewrite (rcmp_round_mis _ _ _ _ _ 8%nat) in RES; [change (Z.of_nat 8) with 8 in RES; lia| lia| change (Z.of_nat 8) with 8; intros t Ht; enum_t t|].
      change (Z.of_nat 8) with 8. replace (ds_strstart X0 + 2 + i + 8) with (ds_strstart X0 + i + 10) by lia. subst pv. congruence. }
    do 4 zs. rle_mis HCL HNC LEN X0 (dl_Aw L + ds_strstart X0 + (i + 8) + 2) (i + 10) false. }
  assert (E8 : arr_get (ds_window X0) (ds_strstart X0 + 2 + i + 8) = pv)
    by (replace (ds_strstart X0 + 2 + i + 8) with (ds_strstart X0 + i + 10) by lia; subst pv; congruence).
  rewrite rcmp_round_all in RES by (intros t Ht; enum_t t).
  do 3 zs. if_cases KL; zify_cond KL; rewrite ?unsigned_lit in KL by lia.
  -
    replace (i + 10 <? 258) with true in RES by (symmetry; apply Z.ltb_lt; lia).
    apply (IH (i + 8)); [lia| lia| exact RES].
  -
    replace (i + 10 <? 258) with false in RES by (symmetry; apply Z.ltb_ge; lia).
    assert (LEN : rl_len (ds_window X0) (ds_strstart X0) = i + 10) by lia.
    do 4 zs. rle_mis HCL HNC LEN X0 (dl_Aw L + ds_strstart X0 + (i + 8) + 2) (i + 10) false.
Qed.

Lemma rle_mtest : forall (Q : machine_state -> Prop) (X0 : deflate_state) (ml : Z)
    (y1 y5 y6 y7 y11 y13 y14 y15 y16 y17 y18 y19 y26 y28 y29 y30 y31 : word) (m : mem),
  RINV L flush rest0 lo r me X0 m ->
  0 <= ds_strstart X0 < 2^32 -> 0 <= ds_sym_next X0 < 2^32 -> 3 <= ml <= 258 ->
  RKdist L flush rest0 lo r F fc me Q (set_match_length X0 ml) ->
  evt psegs Q (MS (rleR L flush r y1 y5 y6 y7 (wz (ds_strstart X0)) y11 (wz ml) y13 y14 y15 y16 y17 y18 y19 y26 y28 y29 y30 y31)
                  F (wz 0x1913c) fc None m (seg_rom psegs)).
Proof using CTX inp.
  intros until m. intros (DR & DOUT & ROOM & [j0 FR] & STK & MU & WM & MI) RSS RSN RML KD.
  pose proof CTX as CTX'. destruct CTX' as [LOsp SP16 LAY BEL IO RELRO DIN]. unfold Z_SLOW_STACK in LOsp. clear SP16.
  destruct DR as [ZS ST]. destruct ST as [GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS LAY1].
  open_A GA. open_D GD. lay_open LAY. below_open BEL. pose proof IO as I0. io_open I0.
  unfold rleR. unfold rle_frame in FR. unfold slow_W in MU.
  unfold RKdist, rleR, Z_RLE_DIST in KD.
  name_mem mA.
  pose proof (munch_refl [(dl_As L, dl_As L + 212)] mA) as MUf. pose proof (wmono_refl psegs mA) as WMf.
  zs. zs. name_mem mB.
  assert (SI : RINV L flush rest0 lo r me (set_match_length X0 ml) mB).
  { tr_groups MUf WMf.
    split; [split|].
    - exact ZS.
    - constructor; [do 5 eexists; unfold dsA_cells; dsred; close_cells GA | exact GB| exact GC| do 5 eexists; unfold dsD_cells; dsred; close_cells GD
        | exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
        | exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lens LENS | exact LAY1].
    - split; [apply (dout_munch _ mA mB L rest0 _ DOUT ROOM MUf WMf); cbn [disjoint_from]; slia|]. split; [exact ROOM|].
      split; [exists j0; exact FR|]. split; [exact STK|]. split; [exact MU|]. split; [exact WM| eassumption]. }
  cbn [ds_strstart ds_sym_next ds_match_length set_match_length] in KD.
  zstep. if_cases K3; [kill_brh K3|].
  eapply KD. exact SI.
Qed.

Lemma rle_scan : forall (Q : machine_state -> Prop) (X0 : deflate_state),
  3 <= ds_lookahead X0 <= 2 * dl_ws L -> 0 < ds_strstart X0 -> ds_strstart X0 + 258 < 2 * dl_ws L ->
  0 <= ds_sym_next X0 < 2^32 ->
  (forall j, 0 <= j < 2 * dl_ws L -> 0 <= arr_get (ds_window X0) j < 256) ->
  ds_w_size X0 = dl_ws L ->
  (rl_early (ds_window X0) (ds_strstart X0) = false -> RKa0 L flush rest0 lo r F fc me Q Z_RLE_LIT0 X0) ->
  (rl_early (ds_window X0) (ds_strstart X0) = true ->
     RKdist L flush rest0 lo r F fc me Q
       (set_match_length X0 (if ds_lookahead X0 <? rl_len (ds_window X0) (ds_strstart X0) then ds_lookahead X0
                             else rl_len (ds_window X0) (ds_strstart X0)))) ->
  RKscan L flush rest0 lo r F fc me Q X0.
Proof using CTX inp.
  intros Q X0 Hla Hss0 Hss RSN Hwb WS KLIT KDIST.
  unfold RKscan. intros until m'. intros SI0. rename m' into m. pose proof SI0 as (DR & DOUT & ROOM & [j0 FR] & STK & MU & WM & MI).
  pose proof CTX as CTX'. destruct CTX' as [LOsp SP16 LAY BEL IO RELRO DIN]. unfold Z_SLOW_STACK in LOsp. clear SP16.
  rewrite ?WS in *.
  destruct DR as [ZS ST]. destruct ST as [GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS LAY1].
  open_A GA. open_win Gwin. lay_open LAY. below_open BEL.
  pose proof (rl_len_bound (ds_window X0) (ds_strstart X0)) as LB.
  pose proof (Hwb (ds_strstart X0 - 1) ltac:(lia)) as Rpv.
  unfold rleR. unfold RKa0, rleR, Z_RLE_LIT0 in KLIT.
  zs. zs.
  ld8 Gwin (ds_window X0) (2 * dl_ws L) (dl_Aw L) (ds_strstart X0 - 1) ltac:(exact Rpv).
  pose proof (Hwb (ds_strstart X0) ltac:(lia)) as Rw0.
  ld8 Gwin (ds_window X0) (2 * dl_ws L) (dl_Aw L) (ds_strstart X0) ltac:(exact Rw0).
  zs. if_cases K1; zify_cond K1; rewrite ?unsigned_lit in K1 by lia.
  { eapply KLIT; [| exact SI0].
    apply (rl_early_mis _ _ 1%nat); [lia| change (Z.of_nat 1) with 1; intros t Ht; lia|].
    change (Z.of_nat 1) with 1. replace (ds_strstart X0 - 1 + 1) with (ds_strstart X0) by lia. congruence. }
  pose proof (Hwb (ds_strstart X0 + 1) ltac:(lia)) as Rw1.
  ld8 Gwin (ds_window X0) (2 * dl_ws L) (dl_Aw L) (ds_strstart X0 + 1) ltac:(exact Rw1).
  zs. if_cases K2; zify_cond K2; rewrite ?unsigned_lit in K2 by lia.
  { eapply KLIT; [| exact SI0].
    apply (rl_early_mis _ _ 2%nat); [lia| change (Z.of_nat 2) with 2; intros t Ht; assert (C : t = 1) by lia; subst t;
                                          replace (ds_strstart X0 - 1 + 1) with (ds_strstart X0) by lia; congruence|].
    change (Z.of_nat 2) with 2. replace (ds_strstart X0 - 1 + 2) with (ds_strstart X0 + 1) by lia. congruence. }
  pose proof (Hwb (ds_strstart X0 + 2) ltac:(lia)) as Rw2.
  ld8 Gwin (ds_window X0) (2 * dl_ws L) (dl_Aw L) (ds_strstart X0 + 2) ltac:(exact Rw2).
  zs. if_cases K3; zify_cond K3; rewrite ?unsigned_lit in K3 by lia.
  { eapply KLIT; [| exact SI0].
    apply (rl_early_mis _ _ 3%nat); [lia| change (Z.of_nat 3) with 3; intros t Ht; assert (C : t = 1 \/ t = 2) by lia;
                                          destruct C as [C|C]; subst t;
                                          [replace (ds_strstart X0 - 1 + 1) with (ds_strstart X0) by lia
                                          |replace (ds_strstart X0 - 1 + 2) with (ds_strstart X0 + 1) by lia]; congruence|].
    change (Z.of_nat 3) with 3. replace (ds_strstart X0 - 1 + 3) with (ds_strstart X0 + 2) by lia. congruence. }
  assert (EARLY : rl_early (ds_window X0) (ds_strstart X0) = true).
  { apply rl_early_all. intros t Ht. assert (C : t = 1 \/ t = 2 \/ t = 3) by lia.
    destruct C as [C|[C|C]]; subst t;
      [replace (ds_strstart X0 - 1 + 1) with (ds_strstart X0) by lia
      |replace (ds_strstart X0 - 1 + 2) with (ds_strstart X0 + 1) by lia
      |replace (ds_strstart X0 - 1 + 3) with (ds_strstart X0 + 2) by lia]; congruence. }
  specialize (KDIST EARLY). clear KLIT.
  zs. zs.
  apply (rle_inner Q X0 y1 y5 y6 y7 y18 y19 y26 y28 y29 y30 y31 m Hwb Hss0 Hss Hla ltac:(lia) ltac:(lia) ltac:(lia) Gwin) with (n := 32%nat);
    [ | | lia | lia | unfold rl_len; replace (ds_strstart X0 + 2 + 0) with (ds_strstart X0 + 2) by lia; lia ].
  -
    intros v13 v15 v16 v17 LE. unfold scanR, rleR.
    replace (if ds_lookahead X0 <? rl_len (ds_window X0) (ds_strstart X0) then ds_lookahead X0 else rl_len (ds_window X0) (ds_strstart X0))
      with (ds_lookahead X0) in KDIST by (destruct (Z.ltb_spec (ds_lookahead X0) (rl_len (ds_window X0) (ds_strstart X0))); lia).
    zs. eapply rle_mtest; [exact SI0| lia| exact RSN| lia| exact KDIST].
  -
    intros v13 v15 v16 v17 LT. unfold scanR, rleR.
    replace (if ds_lookahead X0 <? rl_len (ds_window X0) (ds_strstart X0) then ds_lookahead X0 else rl_len (ds_window X0) (ds_strstart X0))
      with (rl_len (ds_window X0) (ds_strstart X0)) in KDIST by (destruct (Z.ltb_spec (ds_lookahead X0) (rl_len (ds_window X0) (ds_strstart X0))); lia).
    eapply rle_mtest; [exact SI0| lia| exact RSN| lia| exact KDIST].
Qed.
End RSCAN.
