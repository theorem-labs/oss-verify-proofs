(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs. *)
(* Modified by Theorem Labs, 2026-11: its module paths are now those of lib/asan_agrees_alloc_forced_only/. *)
(* Modified by Theorem Labs, 2027-01: the faster step tactics of Lib/WalkMem.v are loaded. *)
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Zp_drep Zp_dkit Zp_trees_iface Zp_defl_iface Zp_slow_model Zp_slow_kit Zgp_defl_iface Zgp_fast_kit Zgp_defl_iface3 Zgp_huff_kit Zgp_rle_kit Zgp_rle_fill.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk FillWinModel
  RefDeflFast1 RefDeflFastM RefDeflFast6 RefDeflSafeW DeflateSafe.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib Require Import asan_agrees_alloc_forced_only.Lib.WalkMem.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Section RRUN0.
Variables (L : dlay) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem).
Hypothesis CTX : slow_ctx L inp rest0 lo r me.

Definition RKscan (Q : machine_state -> Prop) (X0 : deflate_state) : Prop :=
  forall (y1 y5 y6 y7 y12 y13 y14 y15 y16 y17 y18 y19 y26 y28 y29 y30 y31 : word) (m' : mem),
    RINV L flush rest0 lo r me X0 m' ->
    evt psegs Q (MS (rleR L flush r y1 y5 y6 y7 (wz (ds_strstart X0)) (wz (ds_lookahead X0)) y12 y13 y14 y15 y16 y17 y18 y19 y26 y28 y29 y30 y31) F (wz 0x18edc) fc None m' (seg_rom psegs)).

Lemma rle_rung : forall (Q : machine_state -> Prop) (X : deflate_state),
  0 <= ds_strstart X < 2^32 -> 1 <= ds_lookahead X <= 2 * dl_ws L ->
  (ds_lookahead X < 3 \/ ds_strstart X = 0 -> RKa0 L flush rest0 lo r F fc me Q Z_RLE_LIT0 (set_match_length X 0)) ->
  (3 <= ds_lookahead X -> 0 < ds_strstart X -> RKscan Q (set_match_length X 0)) ->
  RKrun L flush rest0 lo r F fc me Q Z_RLE_RUN X.
Proof using CTX inp.
  intros Q X RSS RLA KLIT KSCAN. unfold RKrun. intros until m'. intros (DR & DOUT & ROOM & [j0 FR] & STK & MU & WM & MI).
  pose proof CTX as CTX'. destruct CTX' as [LOsp SP16 LAY BEL IO RELRO DIN]. unfold Z_SLOW_STACK in LOsp. clear SP16.
  destruct DR as [ZS ST]. destruct ST as [GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS LAY1].
  open_A GA. lay_open LAY. below_open BEL. pose proof IO as I0. io_open I0.
  unfold rleR, Z_RLE_RUN. unfold rle_frame in FR. unfold slow_W in MU.
  unfold RKa0, rleR, Z_RLE_LIT0 in KLIT. unfold RKscan, rleR in KSCAN.
  name_mem mA.
  pose proof (munch_refl [(dl_As L, dl_As L + 212)] mA) as MUf. pose proof (wmono_refl psegs mA) as WMf.
  zs. zs. name_mem mB.
  assert (SI : RINV L flush rest0 lo r me (set_match_length X 0) mB).
  { tr_groups MUf WMf.
    split; [split|].
    - exact ZS.
    - constructor; [do 5 eexists; unfold dsA_cells; dsred; close_cells GA | exact GB| exact GC| exact GD
        | exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
        | exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lens LENS | exact LAY1].
    - split; [apply (dout_munch _ mA mB L rest0 _ DOUT ROOM MUf WMf); cbn [disjoint_from]; slia|]. split; [exact ROOM|].
      split; [exists j0; exact FR|]. split; [exact STK|]. split; [exact MU|]. split; [exact WM| eassumption]. }
  cbn [ds_strstart ds_lookahead set_match_length] in KLIT, KSCAN.
  zstep. if_cases K3; zify_cond K3; rewrite ?unsigned_lit in K3 by lia.
  -   eapply (KLIT ltac:(lia)). exact SI.
  - zstep. if_cases K0; zify_cond K0; rewrite ?unsigned_lit in K0 by lia.
    + eapply (KSCAN ltac:(lia) ltac:(lia)). exact SI.
    + zs. eapply (KLIT ltac:(lia)). exact SI.
Qed.

Lemma rle_rung0 : forall (Q : machine_state -> Prop) (X : deflate_state),
  0 <= ds_strstart X < 2^32 -> 259 <= ds_lookahead X <= 2 * dl_ws L ->
  (ds_strstart X = 0 -> RKa0 L flush rest0 lo r F fc me Q Z_RLE_LIT0 (set_match_length X 0)) ->
  (0 < ds_strstart X -> RKscan Q (set_match_length X 0)) ->
  RKrun L flush rest0 lo r F fc me Q Z_RLE_RUN0 X.
Proof using CTX inp.
  intros Q X RSS RLA KLIT KSCAN. unfold RKrun. intros until m'. intros (DR & DOUT & ROOM & [j0 FR] & STK & MU & WM & MI).
  pose proof CTX as CTX'. destruct CTX' as [LOsp SP16 LAY BEL IO RELRO DIN]. unfold Z_SLOW_STACK in LOsp. clear SP16.
  destruct DR as [ZS ST]. destruct ST as [GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS LAY1].
  open_A GA. lay_open LAY. below_open BEL. pose proof IO as I0. io_open I0.
  unfold rleR, Z_RLE_RUN0. unfold rle_frame in FR. unfold slow_W in MU.
  unfold RKa0, rleR, Z_RLE_LIT0 in KLIT. unfold RKscan, rleR in KSCAN.
  name_mem mA.
  pose proof (munch_refl [(dl_As L, dl_As L + 212)] mA) as MUf. pose proof (wmono_refl psegs mA) as WMf.
  zs. zs. name_mem mB.
  assert (SI : RINV L flush rest0 lo r me (set_match_length X 0) mB).
  { tr_groups MUf WMf.
    split; [split|].
    - exact ZS.
    - constructor; [do 5 eexists; unfold dsA_cells; dsred; close_cells GA | exact GB| exact GC| exact GD
        | exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
        | exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lens LENS | exact LAY1].
    - split; [apply (dout_munch _ mA mB L rest0 _ DOUT ROOM MUf WMf); cbn [disjoint_from]; slia|]. split; [exact ROOM|].
      split; [exists j0; exact FR|]. split; [exact STK|]. split; [exact MU|]. split; [exact WM| eassumption]. }
  cbn [ds_strstart ds_lookahead set_match_length] in KLIT, KSCAN.
  zstep. if_cases K0; zify_cond K0; rewrite ?unsigned_lit in K0 by lia.
  - eapply (KLIT ltac:(lia)). exact SI.
  - eapply (KSCAN ltac:(lia)). exact SI.
Qed.
End RRUN0.
