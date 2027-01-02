(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs. *)
(* Modified by Theorem Labs, 2026-11: its module paths are now those of lib/asan_agrees_alloc_forced_only/. *)
From Stdlib Require Import ZArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac Image ZBridge SysStep ITree Nodes Decode Arr FP StoreFast.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import InitMem Z_kit Z_dview Zp_drep Zp_dkit Zp_trees_iface Zp_defl_iface Zp_slow_kit Z_tr_rod Zgp_fast_kit Zgp_defl_iface3 Zgp_huff_kit.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState DeflateLz DeflateBlk FillWinModel.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Definition Z_RLE_AOUT : Z := 0x18e90.
Definition Z_RLE_HEAD : Z := 0x18e9c.
Definition Z_RLE_RUN : Z := 0x18ebc.
Definition Z_RLE_RUN0 : Z := 0x18ed0.
Definition Z_RLE_LIT0 : Z := 0x18f74.
Definition Z_RLE_LIT : Z := 0x18f78.
Definition Z_RLE_FBA : Z := 0x19008.
Definition Z_RLE_MTEST : Z := 0x19138.
Definition Z_RLE_DIST : Z := 0x19148.
Definition Z_RLE_NEEDM : Z := 0x19218.
Definition Z_RLE_TAIL : Z := 0x19220.
Definition Z_RLE_FBB : Z := 0x1922c.
Definition Z_RLE_SYMC : Z := 0x19244.
Definition Z_RLE_FBC : Z := 0x1924c.
Definition Z_RLE_FINB : Z := 0x19300.
Definition Z_RLE_FINC : Z := 0x193c8.
Definition Z_RLE_BDONE : Z := 0x193d4.
Definition Z_RLE_EPI : Z := 0x193d8.

Definition rle_frame (L : dlay) (j0 : list byte) (r : sregs) : list cell :=
  [CB 8 j0; C8 (wz Z_LENGTH_CODE); C8 (wz (dl_As L + 2504)); C8 (r_s11 r); C8 (r_s10 r); C8 (r_s9 r); C8 (r_s8 r); C8 (r_s7 r); C8 (r_s6 r);
   C8 (r_s5 r); C8 (r_s4 r); C8 (r_s3 r); C8 (r_s2 r); C8 (r_s1 r); C8 (r_s0 r); C8 (r_ra r)].

Definition rleR (L : dlay) (flush : Z) (r : sregs) (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x26 x28 x29 x30 x31 : word) : bvmap 5 word :=
  mkR x1 (wz (bv_unsigned (r_sp r) + -128)) (r_gp r) (r_tp r) x5 x6 x7 (wz (dl_As L)) (wz flush) x10 x11 x12 x13 x14 x15 x16 x17 x18 x19
      (wz 4294967295) (wz (dl_As L + 212)) (wz 259) (wz (dl_As L + 5888)) (wz 3) (wz 250) x26 (wz 0x11e88) x28 x29 x30 x31.

Definition RINV (L : dlay) (flush : Z) (rest0 : list byte) (lo : Z) (r : sregs) (me : mem) (X : deflate_state) (m : mem) : Prop :=
  DREP m L X /\ dout m L rest0 (ds_strm X) /\ Box (length (cs_out_rev (ds_strm X)) <= length rest0)%nat
  /\ (exists j0, rw_cells psegs m (bv_unsigned (r_sp r) + -128) (rle_frame L j0 r))
  /\ stk psegs m lo (bv_unsigned (r_sp r) + -128)
  /\ munch (slow_W L rest0 lo r) me m /\ wmono psegs me m /\ mem_inv psegs m.

Definition RK (L : dlay) (flush : Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem)
    (Q : machine_state -> Prop) (pc : Z) (X : deflate_state) : Prop :=
  forall (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y26 y28 y29 y30 y31 : word) (m' : mem),
    RINV L flush rest0 lo r me X m' ->
    evt psegs Q (MS (rleR L flush r y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y26 y28 y29 y30 y31) F (wz pc) fc None m' (seg_rom psegs)).

Definition RKa0 (L : dlay) (flush : Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem)
    (Q : machine_state -> Prop) (pc : Z) (X : deflate_state) : Prop :=
  forall (y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y18 y19 y26 y28 y29 y30 y31 : word) (m' : mem),
    RINV L flush rest0 lo r me X m' ->
    evt psegs Q (MS (rleR L flush r y1 y5 y6 y7 (wz (ds_strstart X)) y11 y12 y13 y14 y15 y16 y17 y18 y19 y26 y28 y29 y30 y31) F (wz pc) fc None m' (seg_rom psegs)).

Definition RKs (L : dlay) (flush : Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem)
    (Q : machine_state -> Prop) (pc : Z) (X : deflate_state) : Prop :=
  forall (y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y26 y28 y29 y30 y31 : word) (m' : mem),
    RINV L flush rest0 lo r me X m' ->
    evt psegs Q (MS (mkR y1 (wz (bv_unsigned (r_sp r) + -128)) (r_gp r) (r_tp r) y5 y6 y7 (wz (dl_As L)) y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19
                          y20 (wz (dl_As L + 212)) (wz 259) (wz (dl_As L + 5888)) (wz 3) (wz 250) y26 (wz 0x11e88) y28 y29 y30 y31)
                     F (wz pc) fc None m' (seg_rom psegs)).

Definition RKret (L : dlay) (flush : Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem)
    (Q : machine_state -> Prop) (code : Z) (X : deflate_state) : Prop :=
  forall (y1 y5 y6 y7 y8 y9 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 : word) (m' : mem),
    RINV L flush rest0 lo r me X m' ->
    evt psegs Q (MS (mkR y1 (wz (bv_unsigned (r_sp r) + -128)) (r_gp r) (r_tp r) y5 y6 y7 y8 y9 (wz code) y11 y12 y13 y14 y15 y16 y17 y18 y19
                          y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
                     F (wz Z_RLE_EPI) fc None m' (seg_rom psegs)).

Section KIT.
Variables (L : dlay) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem).
Hypothesis CTX : slow_ctx L inp rest0 lo r me.

Lemma rle_epi : forall (dF : deflate_state) (code : Z), RKret L flush rest0 lo r F fc me (slow_post_gen r F fc L dF code inp rest0 lo me) code dF.
Proof using CTX.
  intros dF code. unfold RKret. intros until m'. intros (DR & DOUT & _ & [j0 FR] & STK & MU & WM & MI). unfold rle_frame in FR. unfold Z_RLE_EPI.
  pose proof (slow_din L inp rest0 lo r me CTX m' MU) as DIN. unfold slow_W in MU.
  pose proof (sc_lo _ _ _ _ _ _ CTX) as LOsp. unfold Z_SLOW_STACK in LOsp.
  do 15 zs.
  release_frame FR STK (bv_unsigned (r_sp r)).
  apply evt_done. unfold slow_post_gen. do 14 eexists. exists m'.
  split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [exact MI|]. split; [exact STK|].
  split; [exact DR|]. split; [exact DIN| exact DOUT].
Qed.
End KIT.
