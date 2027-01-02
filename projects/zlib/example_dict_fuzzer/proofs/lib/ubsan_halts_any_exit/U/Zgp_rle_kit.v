(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs. *)
(* Modified by Theorem Labs, 2026-12: module paths changed to the copies that stay in other statement libraries of this fuzz target. *)
(* Modified by Theorem Labs, 2027-01: files of asan_agrees_alloc_forced_only are loaded in place of their namesakes in
   plain_halts_any_exit; a comment that says nothing about the proof is taken out. *)

From Stdlib Require Import ZArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib Require Import asan_agrees_alloc_forced_only.Lib.Tac
  asan_agrees_alloc_forced_only.Lib.Image asan_agrees_alloc_forced_only.Lib.ZBridge
  asan_agrees_alloc_forced_only.Lib.SysStep asan_agrees_alloc_forced_only.Lib.ITree
  asan_agrees_alloc_forced_only.Lib.Nodes asan_agrees_alloc_forced_only.Lib.Decode asan_agrees_alloc_forced_only.Lib.Arr
  asan_agrees_alloc_forced_only.Lib.FP asan_agrees_alloc_forced_only.Lib.StoreFast.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib Require Import asan_agrees_alloc_forced_only.P.InitMem
  asan_agrees_alloc_forced_only.P.Z_kit.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.ubsan_halts_any_exit.U Require Import Z_dview Zp_drep Zp_dkit Zp_trees_iface Zp_defl_iface Zp_slow_kit Z_tr_rod Zgp_fast_kit Zp_ukit Zgp_defl_iface3 Zgp_huff_kit.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState DeflateLz DeflateBlk FillWinModel.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Definition Z_RLE_HEAD : Z := 0x194b4.
Definition Z_RLE_RUN : Z := 0x194d4.
Definition Z_RLE_RUN0 : Z := 0x194e8.
Definition Z_RLE_SCAN : Z := 0x194f4.
Definition Z_RLE_MTEST : Z := 0x195f4.
Definition Z_RLE_DIST : Z := 0x19600.
Definition Z_RLE_LIT0 : Z := 0x1972c.
Definition Z_RLE_FBA : Z := 0x19820.
Definition Z_RLE_AOUT : Z := 0x1989c.
Definition Z_RLE_NEEDM : Z := 0x198b8.
Definition Z_RLE_TAIL : Z := 0x198c0.
Definition Z_RLE_FBB : Z := 0x198cc.
Definition Z_RLE_SYMC : Z := 0x1990c.
Definition Z_RLE_FBC : Z := 0x19914.
Definition Z_RLE_FINB : Z := 0x19988.
Definition Z_RLE_FINC : Z := 0x199f4.
Definition Z_RLE_BDONE : Z := 0x19a0c.
Definition Z_RLE_EPI : Z := 0x19a10.
Definition Z_RLE_TRAP : Z := 0x19a4c.

Definition rle_frame (L : dlay) (fj : list byte) (r : sregs) : list cell :=
  [CB 8 fj; C8 (wz (dl_As L + 2504)); C8 (wz (18446744073709551615 - (dl_As L + 2504)));
   C8 (r_s11 r); C8 (r_s10 r); C8 (r_s9 r); C8 (r_s8 r); C8 (r_s7 r); C8 (r_s6 r);
   C8 (r_s5 r); C8 (r_s4 r); C8 (r_s3 r); C8 (r_s2 r); C8 (r_s1 r); C8 (r_s0 r); C8 (r_ra r)].

Definition rleR (L : dlay) (flush : Z) (r : sregs) (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word) : bvmap 5 word :=
  mkR x1 (wz (bv_unsigned (r_sp r) + -128)) (r_gp r) (r_tp r) x5 x6 x7 (wz (dl_As L)) (wz flush) x10 x11 x12 x13 x14 x15 x16 x17
      (wz 4294967295) (wz (-1)) (wz (dl_As L + 212)) (wz 259) (wz 3) (wz 1) (wz (dl_As L + 5888)) (wz (18446744073709551615 - (dl_As L + 212)))
      (wz (-3)) (wz 250) x28 x29 x30 x31.

Definition RINV (L : dlay) (flush : Z) (rest0 : list byte) (lo : Z) (r : sregs) (fj : list byte) (me : mem) (X : deflate_state) (m : mem) : Prop :=
  DREP m L X /\ dout m L rest0 (ds_strm X) /\ Box (length (cs_out_rev (ds_strm X)) <= length rest0)%nat
  /\ rw_cells usegs m (bv_unsigned (r_sp r) + -128) (rle_frame L fj r)
  /\ stk usegs m lo (bv_unsigned (r_sp r) + -128)
  /\ munch (slow_W L rest0 lo r) me m /\ wmono usegs me m /\ mem_inv usegs m.

Definition RK (L : dlay) (flush : Z) (rest0 : list byte) (lo : Z) (r : sregs) (fj : list byte) (F : bvmap 5 word) (fc : bv 32) (me : mem)
    (Q : machine_state -> Prop) (pc : Z) (X : deflate_state) : Prop :=
  forall (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word) (m' : mem),
    RINV L flush rest0 lo r fj me X m' ->
    evt usegs Q (MS (rleR L flush r y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31) F (wz pc) fc None m' (seg_rom usegs)).

Definition RKa0 (L : dlay) (flush : Z) (rest0 : list byte) (lo : Z) (r : sregs) (fj : list byte) (F : bvmap 5 word) (fc : bv 32) (me : mem)
    (Q : machine_state -> Prop) (pc : Z) (X : deflate_state) : Prop :=
  forall (y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word) (m' : mem),
    RINV L flush rest0 lo r fj me X m' ->
    evt usegs Q (MS (rleR L flush r y1 y5 y6 y7 (wz (ds_strstart X)) y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31) F (wz pc) fc None m' (seg_rom usegs)).

Definition RKret (L : dlay) (flush : Z) (rest0 : list byte) (lo : Z) (r : sregs) (fj : list byte) (F : bvmap 5 word) (fc : bv 32) (me : mem)
    (Q : machine_state -> Prop) (code : Z) (X : deflate_state) : Prop :=
  forall (y1 y5 y6 y7 y8 y9 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 : word) (m' : mem),
    RINV L flush rest0 lo r fj me X m' ->
    evt usegs Q (MS (mkR y1 (wz (bv_unsigned (r_sp r) + -128)) (r_gp r) (r_tp r) y5 y6 y7 y8 y9 (wz code) y11 y12 y13 y14 y15 y16 y17 y18 y19
                          y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
                     F (wz Z_RLE_EPI) fc None m' (seg_rom usegs)).

Section KIT.
Variables (L : dlay) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (fj : list byte) (F : bvmap 5 word) (fc : bv 32) (me : mem).
Hypothesis CTX : slow_ctx L inp rest0 lo r me.

Lemma rle_epi : forall (dF : deflate_state) (code : Z), RKret L flush rest0 lo r fj F fc me (slow_post_gen r F fc L dF code inp rest0 lo me) code dF.
Proof.
  intros dF code. unfold RKret. intros until m'. intros (DR & DOUT & _ & FR & STK & MU & WM & MI). unfold rle_frame in FR. unfold Z_RLE_EPI.
  pose proof (slow_din L inp rest0 lo r me CTX m' MU) as DIN. unfold slow_W in MU.
  pose proof (sc_lo _ _ _ _ _ _ CTX) as LOsp. unfold Z_SLOW_STACK in LOsp.
  do 15 zs.
  release_frame FR STK (bv_unsigned (r_sp r)).
  apply evt_done. unfold slow_post_gen. do 14 eexists. exists m'.
  split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [exact MI|]. split; [exact STK|].
  split; [exact DR|]. split; [exact DIN| exact DOUT].
Qed.
End KIT.
