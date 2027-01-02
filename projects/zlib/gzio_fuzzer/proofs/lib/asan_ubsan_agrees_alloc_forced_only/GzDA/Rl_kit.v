(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/P/Zg_fast_kit.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 57 of its 94 lines of code are new or changed and 54 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_halts_any_exit/GzDA/Rl_kit.v of this fuzz target, with its module paths changed. *)
(* reloc-zl14g5 af260ba2d2aad856ecd176ae0e862965 *)
                                                  

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import InitMem Z_kit Z_dview Z_drep Z_dkit Z_trees_iface Z_defl_iface Z_slow_kit Z_tr_rod.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState DeflateLz DeflateBlk FillWinModel.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Definition Z_RLE_AOUT : Z := 0x1b438.
Definition Z_RLE_HEAD : Z := 0x1b444.
Definition Z_RLE_SCAN : Z := 0x1b484.
Definition Z_RLE_LIT : Z := 0x1b520.
Definition Z_RLE_FBA : Z := 0x1b5b0.
Definition Z_RLE_MATCH : Z := 0x1b6f0.
Definition Z_RLE_TAIL : Z := 0x1b7c8.
Definition Z_RLE_FBB : Z := 0x1b7d4.
Definition Z_RLE_SYMC : Z := 0x1b7ec.
Definition Z_RLE_FBC : Z := 0x1b7f4.
Definition Z_RLE_FINB : Z := 0x1b8a8.
Definition Z_RLE_FINC : Z := 0x1b970.
Definition Z_RLE_EPI : Z := 0x1b980.

Definition rle_frame (L : dlay) (j0 : list byte) (r : sregs) : list cell :=
  [CB 8 j0; C8 (wz Z_LENGTH_CODE); C8 (wz (dl_As L + 2504));
   C8 (r_s11 r); C8 (r_s10 r); C8 (r_s9 r); C8 (r_s8 r); C8 (r_s7 r); C8 (r_s6 r); C8 (r_s5 r); C8 (r_s4 r);
   C8 (r_s3 r); C8 (r_s2 r); C8 (r_s1 r); C8 (r_s0 r); C8 (r_ra r)].

Definition rleR (L : dlay) (flush : Z) (r : sregs) (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x26 x28 x29 x30 x31 : word)
    : bvmap 5 word :=
  mkR x1 (wz (bv_unsigned (r_sp r) + -128)) (r_gp r) (r_tp r) x5 x6 x7 (wz (dl_As L)) (wz flush) x10 x11 x12 x13 x14 x15 x16 x17 x18 x19
      (wz 4294967295) (wz (dl_As L + 212)) (wz 259) (wz (dl_As L + 5888)) (wz 3) (wz 250) x26 (wz 0x12430) x28 x29 x30 x31.

Definition RINV (L : dlay) (rest0 : list byte) (lo : Z) (r : sregs) (me : mem) (X : deflate_state) (m : mem) : Prop :=
  DREP m L X /\ dout m L rest0 (ds_strm X) /\ Box (length (cs_out_rev (ds_strm X)) <= length rest0)%nat
  /\ (exists j0, rw_cells psegs m (bv_unsigned (r_sp r) + -128) (rle_frame L j0 r))
  /\ stk psegs m lo (bv_unsigned (r_sp r) + -128)
  /\ munch (slow_W L rest0 lo r) me m /\ wmono psegs me m /\ mem_inv psegs m.

(** the loop's points, the fixed registers held *)
Definition RK (L : dlay) (flush : Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem)
    (Q : machine_state -> Prop) (pc : Z) (X : deflate_state) : Prop :=
  forall (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y26 y28 y29 y30 y31 : word) (m' : mem),
    RINV L rest0 lo r me X m' ->
    evt psegs Q (MS (rleR L flush r y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y26 y28 y29 y30 y31) F (wz pc) fc None m' (seg_rom psegs)).

(** the literal: a0 = strstart, a1 = sym_next *)
Definition RKL (L : dlay) (flush : Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem)
    (Q : machine_state -> Prop) (X : deflate_state) : Prop :=
  forall (y1 y5 y6 y7 y12 y13 y14 y15 y16 y17 y18 y19 y26 y28 y29 y30 y31 : word) (m' : mem),
    RINV L rest0 lo r me X m' ->
    evt psegs Q (MS (rleR L flush r y1 y5 y6 y7 (wz (ds_strstart X)) (wz (ds_sym_next X)) y12 y13 y14 y15 y16 y17 y18 y19 y26 y28 y29 y30 y31)
                    F (wz Z_RLE_LIT) fc None m' (seg_rom psegs)).

(** the run scan: a0 = strstart, a1 = lookahead *)
Definition RKS (L : dlay) (flush : Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem)
    (Q : machine_state -> Prop) (X : deflate_state) : Prop :=
  forall (y1 y5 y6 y7 y12 y13 y14 y15 y16 y17 y18 y19 y26 y28 y29 y30 y31 : word) (m' : mem),
    RINV L rest0 lo r me X m' ->
    evt psegs Q (MS (rleR L flush r y1 y5 y6 y7 (wz (ds_strstart X)) (wz (ds_lookahead X)) y12 y13 y14 y15 y16 y17 y18 y19 y26 y28 y29 y30 y31)
                    F (wz Z_RLE_SCAN) fc None m' (seg_rom psegs)).

(** the match: a1 = sym_next, a2 = match_length *)
Definition RKM (L : dlay) (flush : Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem)
    (Q : machine_state -> Prop) (X : deflate_state) : Prop :=
  forall (y1 y5 y6 y7 y10 y13 y14 y15 y16 y17 y18 y19 y26 y28 y29 y30 y31 : word) (m' : mem),
    RINV L rest0 lo r me X m' ->
    evt psegs Q (MS (rleR L flush r y1 y5 y6 y7 y10 (wz (ds_sym_next X)) (wz (ds_match_length X)) y13 y14 y15 y16 y17 y18 y19 y26 y28 y29 y30 y31)
                    F (wz Z_RLE_MATCH) fc None m' (seg_rom psegs)).

(** the in-loop flush site: a0 holds the new strstart *)
Definition RKA (L : dlay) (flush : Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem)
    (Q : machine_state -> Prop) (X : deflate_state) : Prop :=
  forall (y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y18 y19 y26 y28 y29 y30 y31 : word) (m' : mem),
    RINV L rest0 lo r me X m' ->
    evt psegs Q (MS (rleR L flush r y1 y5 y6 y7 (wz (ds_strstart X)) y11 y12 y13 y14 y15 y16 y17 y18 y19 y26 y28 y29 y30 y31)
                    F (wz Z_RLE_FBA) fc None m' (seg_rom psegs)).

(** after the tail's flush blocks: s0 and the frame only *)
Definition RKs (L : dlay) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem)
    (Q : machine_state -> Prop) (pc : Z) (X : deflate_state) : Prop :=
  forall (y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 : word) (m' : mem),
    RINV L rest0 lo r me X m' ->
    evt psegs Q (MS (mkR y1 (wz (bv_unsigned (r_sp r) + -128)) (r_gp r) (r_tp r) y5 y6 y7 (wz (dl_As L)) y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19
                          y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
                     F (wz pc) fc None m' (seg_rom psegs)).

(** the epilogue, a0 = the block state's code *)
Definition RKret (L : dlay) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem)
    (Q : machine_state -> Prop) (code : Z) (X : deflate_state) : Prop :=
  forall (y1 y5 y6 y7 y8 y9 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 : word) (m' : mem),
    RINV L rest0 lo r me X m' ->
    evt psegs Q (MS (mkR y1 (wz (bv_unsigned (r_sp r) + -128)) (r_gp r) (r_tp r) y5 y6 y7 y8 y9 (wz code) y11 y12 y13 y14 y15 y16 y17 y18 y19
                          y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
                     F (wz Z_RLE_EPI) fc None m' (seg_rom psegs)).

Section KIT.
Variables (L : dlay) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem).
Hypothesis CTX : slow_ctx L inp rest0 lo r me.

Lemma rle_epi : forall (dF : deflate_state) (code : Z), RKret L rest0 lo r F fc me (slow_post_gen r F fc L dF code inp rest0 lo me) code dF.
Proof.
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
