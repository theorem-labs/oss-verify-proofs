(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs. *)
(* Modified by Theorem Labs, 2026-12: module paths changed to the copies that stay in other statement libraries of this fuzz target. *)
(* Modified by Theorem Labs, 2027-01: files of asan_agrees_alloc_forced_only are loaded in place of their namesakes in
   plain_halts_any_exit; a comment that says nothing about the proof is taken out. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib Require Import asan_agrees_alloc_forced_only.Lib.Tac
  asan_agrees_alloc_forced_only.Lib.Image asan_agrees_alloc_forced_only.Lib.ZBridge
  asan_agrees_alloc_forced_only.Lib.Arr.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib Require Import asan_agrees_alloc_forced_only.P.Z_kit.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.ubsan_halts_any_exit.U Require Import Z_dview Zp_drep Zp_dkit Zp_trees_iface Zp_defl_iface Zp_slow_model Zp_slow_kit Z_lmatch_model Zp_ukit
  Zgp_fast_kit Zgp_defl_iface3 Zgp_huff_kit Zgp_rle_kit Zgp_rle_model Zgp_rle_fill Zgp_rle_run0.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk FillWinModel RefDeflFast1 RefDeflFastM RefDeflFast2 RefDeflFast3 RefDeflFast6 DeflateSafe RefDeflSafeL4.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Ltac gE := zstep; lazymatch goal with |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
  replace c with false; [cbv iota| symmetry; first [apply eqb_neg_false | apply eqb_neg_false']; lia] end.
Ltac gTRAP := first [gF | gN | gE].

Section RSCAN.
Variables (L : dlay) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (fj : list byte) (F : bvmap 5 word) (fc : bv 32) (me : mem).
Hypothesis CTX : slow_ctx L inp rest0 lo r me.

Definition RKdist (Q : machine_state -> Prop) (X2 : deflate_state) : Prop :=
  forall (y1 y5 y6 y7 y10 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word) (m' : mem),
    RINV L flush rest0 lo r fj me X2 m' ->
    evt usegs Q (MS (rleR L flush r y1 y5 y6 y7 y10 (wz (ds_match_length X2)) y12 y13 y14 y15 y16 y17 y28 y29 y30 y31)
                    F (wz Z_RLE_DIST) fc None m' (seg_rom usegs)).

Definition scanR (X0 : deflate_state) (y1 y5 y6 y7 y28 y29 y30 y31 : word) (x11 x12 x14 x15 x16 x17 : word) : bvmap 5 word :=
  rleR L flush r y1 y5 y6 y7 (wz (ds_lookahead X0)) x11 x12 (wz (arr_get (ds_window X0) (ds_strstart X0 - 1))) x14 x15 x16 x17
       y28 y29 y30 y31.

Ltac rle_cmp Hwb Gwin X0 i k :=
  pose proof (Hwb (ds_strstart X0 + i + k) ltac:(lia));
  ld8 Gwin (ds_window X0) (2 * dl_ws L) (dl_Aw L) (ds_strstart X0 + i + k) ltac:(assumption).

Ltac rle_mis HX LEN X0 ptr :=
  replace (wz ptr) with (wz (dl_Aw L + ds_strstart X0 + rl_len (ds_window X0) (ds_strstart X0))) by (f_equal; lia);
  apply HX.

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

Lemma rle_inner : forall (Q : machine_state -> Prop) (X0 : deflate_state) (y1 y5 y6 y7 y28 y29 y30 y31 : word) (m : mem),
  (forall j, 0 <= j < 2 * dl_ws L -> 0 <= arr_get (ds_window X0) j < 256) ->
  0 < ds_strstart X0 -> ds_strstart X0 + 258 < 2 * dl_ws L -> 3 <= ds_lookahead X0 <= 2 * dl_ws L ->
  512 <= dl_ws L <= 32768 -> 0 < dl_Aw L -> dl_Aw L + 2 * dl_ws L < 2^62 ->
  u8arr usegs m (dl_Aw L) (av8 (ds_window X0) (2 * dl_ws L)) ->
  (forall v11 v14 v15 v17,
     evt usegs Q (MS (scanR X0 y1 y5 y6 y7 y28 y29 y30 y31 v11 (wz (dl_Aw L + ds_strstart X0 + 258)) v14 v15
                            (wz (dl_Aw L + ds_strstart X0 + rl_len (ds_window X0) (ds_strstart X0))) v17)
                     F (wz 0x195e4) fc None m (seg_rom usegs))) ->
  forall (n : nat) (i : Z) (v15 v16 v17 : word), (1 <= n <= 32)%nat -> i = 8 * (32 - Z.of_nat n) ->
  rle_cmp_loop (S n) (ds_window X0) (arr_get (ds_window X0) (ds_strstart X0 - 1)) (ds_strstart X0 + 2 + i) (ds_strstart X0 + 258)
    = rl_len (ds_window X0) (ds_strstart X0) + ds_strstart X0 ->
  evt usegs Q (MS (scanR X0 y1 y5 y6 y7 y28 y29 y30 y31
                     (wz (dl_Aw L + ds_strstart X0)) (wz (dl_Aw L + ds_strstart X0 + 258)) (wz i) v15 v16 v17)
                  F (wz 0x1954c) fc None m (seg_rom usegs)).
Proof.
  intros Q X0 y1 y5 y6 y7 y28 y29 y30 y31 m Hwb Hss0 Hss Hla Rws0 RAw0 RAw Gwin HX.
  induction n as [|n IH]; intros i v15 v16 v17 Hn Hi RES; [lia|].
  pose proof (rl_len_bound (ds_window X0) (ds_strstart X0)) as LB.
  pose proof (Hwb (ds_strstart X0 - 1) ltac:(lia)) as Rpv.
  set (pv := arr_get (ds_window X0) (ds_strstart X0 - 1)) in *.
  unfold scanR, rleR in *.
  zstep.   gTRAP.
  zstep. rle_cmp Hwb Gwin X0 i 3. zs. if_cases K1; zify_cond K1; rewrite ?unsigned_lit in K1 by lia.
  { assert (LEN : rl_len (ds_window X0) (ds_strstart X0) = i + 3).
    { rewrite (rcmp_round_mis _ _ _ _ _ 1%nat) in RES; [change (Z.of_nat 1) with 1 in RES; lia| lia| change (Z.of_nat 1) with 1; intros t Ht; lia|].
      change (Z.of_nat 1) with 1. replace (ds_strstart X0 + 2 + i + 1) with (ds_strstart X0 + i + 3) by lia. subst pv. congruence. }
    rle_mis HX LEN X0 (dl_Aw L + ds_strstart X0 + i + 3). }
  gTRAP.
  assert (E1 : arr_get (ds_window X0) (ds_strstart X0 + 2 + i + 1) = pv)
    by (replace (ds_strstart X0 + 2 + i + 1) with (ds_strstart X0 + i + 3) by lia; subst pv; congruence).
  zstep. rle_cmp Hwb Gwin X0 i 4. zs. if_cases K2; zify_cond K2; rewrite ?unsigned_lit in K2 by lia.
  { assert (LEN : rl_len (ds_window X0) (ds_strstart X0) = i + 4).
    { rewrite (rcmp_round_mis _ _ _ _ _ 2%nat) in RES; [change (Z.of_nat 2) with 2 in RES; lia| lia| change (Z.of_nat 2) with 2; intros t Ht; enum_t t|].
      change (Z.of_nat 2) with 2. replace (ds_strstart X0 + 2 + i + 2) with (ds_strstart X0 + i + 4) by lia. subst pv. congruence. }
    rle_mis HX LEN X0 (dl_Aw L + ds_strstart X0 + i + 4). }
  gTRAP.
  assert (E2 : arr_get (ds_window X0) (ds_strstart X0 + 2 + i + 2) = pv)
    by (replace (ds_strstart X0 + 2 + i + 2) with (ds_strstart X0 + i + 4) by lia; subst pv; congruence).
  zstep. rle_cmp Hwb Gwin X0 i 5. zs. if_cases K3; zify_cond K3; rewrite ?unsigned_lit in K3 by lia.
  { assert (LEN : rl_len (ds_window X0) (ds_strstart X0) = i + 5).
    { rewrite (rcmp_round_mis _ _ _ _ _ 3%nat) in RES; [change (Z.of_nat 3) with 3 in RES; lia| lia| change (Z.of_nat 3) with 3; intros t Ht; enum_t t|].
      change (Z.of_nat 3) with 3. replace (ds_strstart X0 + 2 + i + 3) with (ds_strstart X0 + i + 5) by lia. subst pv. congruence. }
    rle_mis HX LEN X0 (dl_Aw L + ds_strstart X0 + i + 5). }
  gTRAP.
  assert (E3 : arr_get (ds_window X0) (ds_strstart X0 + 2 + i + 3) = pv)
    by (replace (ds_strstart X0 + 2 + i + 3) with (ds_strstart X0 + i + 5) by lia; subst pv; congruence).
  zstep. rle_cmp Hwb Gwin X0 i 6. zs. if_cases K4; zify_cond K4; rewrite ?unsigned_lit in K4 by lia.
  { assert (LEN : rl_len (ds_window X0) (ds_strstart X0) = i + 6).
    { rewrite (rcmp_round_mis _ _ _ _ _ 4%nat) in RES; [change (Z.of_nat 4) with 4 in RES; lia| lia| change (Z.of_nat 4) with 4; intros t Ht; enum_t t|].
      change (Z.of_nat 4) with 4. replace (ds_strstart X0 + 2 + i + 4) with (ds_strstart X0 + i + 6) by lia. subst pv. congruence. }
    rle_mis HX LEN X0 (dl_Aw L + ds_strstart X0 + i + 6). }
  gTRAP.
  assert (E4 : arr_get (ds_window X0) (ds_strstart X0 + 2 + i + 4) = pv)
    by (replace (ds_strstart X0 + 2 + i + 4) with (ds_strstart X0 + i + 6) by lia; subst pv; congruence).
  zstep. rle_cmp Hwb Gwin X0 i 7. zs. if_cases K5; zify_cond K5; rewrite ?unsigned_lit in K5 by lia.
  { assert (LEN : rl_len (ds_window X0) (ds_strstart X0) = i + 7).
    { rewrite (rcmp_round_mis _ _ _ _ _ 5%nat) in RES; [change (Z.of_nat 5) with 5 in RES; lia| lia| change (Z.of_nat 5) with 5; intros t Ht; enum_t t|].
      change (Z.of_nat 5) with 5. replace (ds_strstart X0 + 2 + i + 5) with (ds_strstart X0 + i + 7) by lia. subst pv. congruence. }
    rle_mis HX LEN X0 (dl_Aw L + ds_strstart X0 + i + 7). }
  gTRAP.
  assert (E5 : arr_get (ds_window X0) (ds_strstart X0 + 2 + i + 5) = pv)
    by (replace (ds_strstart X0 + 2 + i + 5) with (ds_strstart X0 + i + 7) by lia; subst pv; congruence).
  zstep. rle_cmp Hwb Gwin X0 i 8. zs. if_cases K6; zify_cond K6; rewrite ?unsigned_lit in K6 by lia.
  { assert (LEN : rl_len (ds_window X0) (ds_strstart X0) = i + 8).
    { rewrite (rcmp_round_mis _ _ _ _ _ 6%nat) in RES; [change (Z.of_nat 6) with 6 in RES; lia| lia| change (Z.of_nat 6) with 6; intros t Ht; enum_t t|].
      change (Z.of_nat 6) with 6. replace (ds_strstart X0 + 2 + i + 6) with (ds_strstart X0 + i + 8) by lia. subst pv. congruence. }
    rle_mis HX LEN X0 (dl_Aw L + ds_strstart X0 + i + 8). }
  gTRAP.
  assert (E6 : arr_get (ds_window X0) (ds_strstart X0 + 2 + i + 6) = pv)
    by (replace (ds_strstart X0 + 2 + i + 6) with (ds_strstart X0 + i + 8) by lia; subst pv; congruence).
  zstep. rle_cmp Hwb Gwin X0 i 9. zs. if_cases K7; zify_cond K7; rewrite ?unsigned_lit in K7 by lia.
  { assert (LEN : rl_len (ds_window X0) (ds_strstart X0) = i + 9).
    { rewrite (rcmp_round_mis _ _ _ _ _ 7%nat) in RES; [change (Z.of_nat 7) with 7 in RES; lia| lia| change (Z.of_nat 7) with 7; intros t Ht; enum_t t|].
      change (Z.of_nat 7) with 7. replace (ds_strstart X0 + 2 + i + 7) with (ds_strstart X0 + i + 9) by lia. subst pv. congruence. }
    rle_mis HX LEN X0 (dl_Aw L + ds_strstart X0 + i + 9). }
  gTRAP.
  assert (E7 : arr_get (ds_window X0) (ds_strstart X0 + 2 + i + 7) = pv)
    by (replace (ds_strstart X0 + 2 + i + 7) with (ds_strstart X0 + i + 9) by lia; subst pv; congruence).
  rle_cmp Hwb Gwin X0 i 10. zstep.   zs. if_cases K8; zify_cond K8; rewrite ?unsigned_lit in K8 by lia.
  { assert (LEN : rl_len (ds_window X0) (ds_strstart X0) = i + 10).
    { rewrite (rcmp_round_mis _ _ _ _ _ 8%nat) in RES; [change (Z.of_nat 8) with 8 in RES; lia| lia| change (Z.of_nat 8) with 8; intros t Ht; enum_t t|].
      change (Z.of_nat 8) with 8. replace (ds_strstart X0 + 2 + i + 8) with (ds_strstart X0 + i + 10) by lia. subst pv. congruence. }
    zstep. zstep. rle_mis HX LEN X0 (dl_Aw L + ds_strstart X0 + (i + 8) + 2). }
  assert (E8 : arr_get (ds_window X0) (ds_strstart X0 + 2 + i + 8) = pv)
    by (replace (ds_strstart X0 + 2 + i + 8) with (ds_strstart X0 + i + 10) by lia; subst pv; congruence).
  rewrite rcmp_round_all in RES by (intros t Ht; enum_t t).
  zstep. zstep. zs. if_cases KL; zify_cond KL; rewrite ?unsigned_lit in KL by lia.
  -
    replace (i + 10 <? 258) with true in RES by (symmetry; apply Z.ltb_lt; lia).
    apply (IH (i + 8)); [lia| lia| exact RES].
  -
    replace (i + 10 <? 258) with false in RES by (symmetry; apply Z.ltb_ge; lia).
    assert (LEN : rl_len (ds_window X0) (ds_strstart X0) = i + 10) by lia.
    zstep. zstep. rle_mis HX LEN X0 (dl_Aw L + ds_strstart X0 + (i + 8) + 2).
Qed.

Lemma rle_mtest : forall (Q : machine_state -> Prop) (X0 : deflate_state) (ml : Z)
    (y1 y5 y6 y7 y10 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word) (m : mem),
  RINV L flush rest0 lo r fj me X0 m ->
  3 <= ml <= 258 ->
  RKdist Q (set_match_length X0 ml) ->
  evt usegs Q (MS (rleR L flush r y1 y5 y6 y7 y10 (wz ml) y12 y13 y14 y15 y16 y17 y28 y29 y30 y31)
                  F (wz Z_RLE_MTEST) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros (DR & DOUT & ROOM & FR & STK & MU & WM & MI) RML KD.
  pose proof CTX as CTX'. destruct CTX' as [LOsp SP16 LAY BEL IO RELRO DIN]. unfold Z_SLOW_STACK in LOsp. clear SP16.
  destruct DR as [ZS ST]. destruct ST as [GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS LAY1].
  open_A GA. lay_open LAY. below_open BEL. pose proof IO as I0. io_open I0.
  unfold rleR, Z_RLE_MTEST. unfold rle_frame in FR. unfold slow_W in MU.
  unfold RKdist, rleR, Z_RLE_DIST in KD.
  name_mem mA.
  pose proof (munch_refl [(dl_As L, dl_As L + 212)] mA) as MUf. pose proof (wmono_refl usegs mA) as WMf.
  zs. name_mem mB.
  assert (SI : RINV L flush rest0 lo r fj me (set_match_length X0 ml) mB).
  { tr_groups MUf WMf.
    split; [split|].
    - exact ZS.
    - constructor; [do 5 eexists; unfold dsA_cells; dsred; close_cells GA | exact GB| exact GC| exact GD
        | exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
        | exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lens LENS | exact LAY1].
    - split; [apply (dout_munch _ mA mB L rest0 _ DOUT ROOM MUf WMf); cbn [disjoint_from]; slia|]. split; [exact ROOM|].
      split; [exact FR|]. split; [exact STK|]. split; [exact MU|]. split; [exact WM| eassumption]. }
  cbn [ds_match_length set_match_length] in KD.
  zstep. zstep. if_cases K3; [kill_brh K3|].
  eapply KD. exact SI.
Qed.

Lemma rle_exit : forall (Q : machine_state -> Prop) (X0 : deflate_state)
    (y1 y5 y6 y7 y11 y13 y14 y15 y17 y28 y29 y30 y31 : word) (m : mem),
  RINV L flush rest0 lo r fj me X0 m ->
  3 <= ds_lookahead X0 <= 2 * dl_ws L -> 0 < ds_strstart X0 -> ds_strstart X0 + 258 < 2 * dl_ws L ->
  RKdist Q (set_match_length X0 (if ds_lookahead X0 <? rl_len (ds_window X0) (ds_strstart X0) then ds_lookahead X0
                                  else rl_len (ds_window X0) (ds_strstart X0))) ->
  evt usegs Q (MS (rleR L flush r y1 y5 y6 y7 (wz (ds_lookahead X0)) y11 (wz (dl_Aw L + ds_strstart X0 + 258)) y13 y14 y15
                        (wz (dl_Aw L + ds_strstart X0 + rl_len (ds_window X0) (ds_strstart X0))) y17 y28 y29 y30 y31)
                  F (wz 0x195e4) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros SI Hla Hss0 Hss KD.
  pose proof (sc_lay _ _ _ _ _ _ CTX) as LAY. lay_open LAY. pose proof (lo_w _ LAY) as BKw. unfold blk_ok in BKw.
  pose proof (rl_len_bound (ds_window X0) (ds_strstart X0)) as LB.
  set (len := rl_len (ds_window X0) (ds_strstart X0)) in *.
  unfold rleR.
  zs. zs. rewrite ?swrap32_mod64 by lia.
  replace (wz (dl_Aw L + ds_strstart X0 + len - (dl_Aw L + ds_strstart X0 + 258) + 258)) with (wz len) by (f_equal; lia).
  zstep. if_cases KC; zify_cond KC; rewrite ?unsigned_lit in KC by lia.
  -
    replace (if ds_lookahead X0 <? len then ds_lookahead X0 else len) with len in KD by (destruct (Z.ltb_spec (ds_lookahead X0) len); lia).
    eapply rle_mtest; [exact SI| lia| exact KD].
  -
    replace (if ds_lookahead X0 <? len then ds_lookahead X0 else len) with (ds_lookahead X0) in KD by (destruct (Z.ltb_spec (ds_lookahead X0) len); lia).
    zstep. eapply rle_mtest; [exact SI| lia| exact KD].
Qed.

Lemma rle_scan : forall (Q : machine_state -> Prop) (X0 : deflate_state),
  3 <= ds_lookahead X0 <= 2 * dl_ws L -> 0 < ds_strstart X0 -> ds_strstart X0 + 258 < 2 * dl_ws L ->
  0 <= ds_sym_next X0 < 2^32 ->
  (forall j, 0 <= j < 2 * dl_ws L -> 0 <= arr_get (ds_window X0) j < 256) ->
  ds_w_size X0 = dl_ws L ->
  (rl_early (ds_window X0) (ds_strstart X0) = false -> RK L flush rest0 lo r fj F fc me Q Z_RLE_LIT0 X0) ->
  (rl_early (ds_window X0) (ds_strstart X0) = true ->
     RKdist Q (set_match_length X0 (if ds_lookahead X0 <? rl_len (ds_window X0) (ds_strstart X0) then ds_lookahead X0
                                     else rl_len (ds_window X0) (ds_strstart X0)))) ->
  RKscan L flush rest0 lo r fj F fc me Q X0.
Proof.
  intros Q X0 Hla Hss0 Hss RSN Hwb WS KLIT KDIST.
  unfold RKscan. intros until m'. intros SI0. rename m' into m. pose proof SI0 as (DR & DOUT & ROOM & FR & STK & MU & WM & MI).
  pose proof CTX as CTX'. destruct CTX' as [LOsp SP16 LAY BEL IO RELRO DIN]. unfold Z_SLOW_STACK in LOsp. clear SP16.
  rewrite ?WS in *.
  destruct DR as [ZS ST]. destruct ST as [GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS LAY1].
  open_A GA. open_win Gwin. lay_open LAY. below_open BEL.
  pose proof (lo_w _ LAY) as BKw. unfold blk_ok in BKw.
  pose proof (rl_len_bound (ds_window X0) (ds_strstart X0)) as LB.
  pose proof (Hwb (ds_strstart X0 - 1) ltac:(lia)) as Rpv.
  unfold rleR, Z_RLE_SCAN. unfold RK, rleR, Z_RLE_LIT0 in KLIT.
  zs. zstep.
  gF. gF. gF. gF.
  zstep.   gTRAP.
  ld8 Gwin (ds_window X0) (2 * dl_ws L) (dl_Aw L) (ds_strstart X0 - 1) ltac:(exact Rpv).
  pose proof (Hwb (ds_strstart X0) ltac:(lia)) as Rw0.
  ld8 Gwin (ds_window X0) (2 * dl_ws L) (dl_Aw L) (ds_strstart X0) ltac:(exact Rw0).
  zs. if_cases K1; zify_cond K1; rewrite ?unsigned_lit in K1 by lia.
  { eapply KLIT; [| exact SI0].
    apply (rl_early_mis _ _ 1%nat); [lia| change (Z.of_nat 1) with 1; intros t Ht; lia|].
    change (Z.of_nat 1) with 1. replace (ds_strstart X0 - 1 + 1) with (ds_strstart X0) by lia. congruence. }
  gTRAP. zstep.
  pose proof (Hwb (ds_strstart X0 + 1) ltac:(lia)) as Rw1.
  ld8 Gwin (ds_window X0) (2 * dl_ws L) (dl_Aw L) (ds_strstart X0 + 1) ltac:(exact Rw1).
  zs. if_cases K2; zify_cond K2; rewrite ?unsigned_lit in K2 by lia.
  { eapply KLIT; [| exact SI0].
    apply (rl_early_mis _ _ 2%nat); [lia| change (Z.of_nat 2) with 2; intros t Ht; assert (C : t = 1) by lia; subst t;
                                          replace (ds_strstart X0 - 1 + 1) with (ds_strstart X0) by lia; congruence|].
    change (Z.of_nat 2) with 2. replace (ds_strstart X0 - 1 + 2) with (ds_strstart X0 + 1) by lia. congruence. }
  gTRAP.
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
  zstep. gTRAP.
  zstep. zstep.
  apply (rle_inner Q X0 y1 y5 y6 y7 y28 y29 y30 y31 m Hwb Hss0 Hss Hla ltac:(lia) ltac:(lia) ltac:(lia) Gwin) with (n := 32%nat);
    [ | lia | lia | unfold rl_len; replace (ds_strstart X0 + 2 + 0) with (ds_strstart X0 + 2) by lia; lia ].
  intros v11 v14 v15 v17. unfold scanR, rleR.
  eapply rle_exit; [exact SI0| exact Hla| exact Hss0| exact Hss| exact KDIST].
Qed.
End RSCAN.
