(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*              D3 port (                     ) of live GzDA/Rl_kit.v md5                                  onto rt292 *)
(** * GzDA.Rl_kit: deflate_rle's machine frame and continuation shapes (row 6)
(* reloc_lits: moved to the unpatched link (inv3) *)

    deflate_rle at         saves ra and s0..s11 in a 128-byte frame, above three locals: [sp] = _dist_code's
    address and [sp + 8] = _length_code's (both read from the GOT at        ), [sp + 16] = s + 2504 (dyn_dtree).
    Through its loop it keeps s0 = s, s1 = flush, s4 = 0xffffffff, s5 = s + 212 (dyn_ltree), s6 = 259,
    s7 = s + 5888 (sym_buf's cell), s8 = 250 and s11 = 3 ([rleR]); s2, s3, s9, s10 are the inlined
    flush_pending's scratch.  The shapes follow [Hf_kit]; the loop's two extra points are the literal ([RKL],
    a0 = strstart, a1 = sym_next) and the match ([RKM], a1 = sym_next, a2 = match_length). *)
(* 1.4 (                  , round B:             's rt14g-r23w Rl_kitG 1.4 changes carried to this non-G kit, as
          's hz-r13 GzDA/Rl_kit did for gzio): the 1.4 prologue of deflate_rle at         sets s8 = 3, s9 = 250 and
   s11 =         (auipc at        ; _dist_code at         is read as 608(s11)); sp+8 = _length_code and sp+16 =
   &dyn_dtree as before; the frame word at sp+0 is no longer written (1.3.1 kept _dist_code there).  So [rle_frame]
   takes a junk word j0 first and [rleR] loses its free x25 (s9 is now 250).  The pcs below are already the 1.4
   ones. *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Image
  ubsan_halts.Lib.ZBridge ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.InitMem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.P.Z_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_trees_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_defl_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_slow_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.P.Z_tr_rod.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.DeflateLz ubsan_halts.Z.DeflateBlk ubsan_halts.Z.FillWinModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZL2W.RtImage.
Local Notation psegs := RtImage.rt_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Definition Z_RLE_AOUT : Z := (symaddr (Symbols.Plain.s_deflate_rle + 0x84)%Z).
Definition Z_RLE_HEAD : Z := (symaddr (Symbols.Plain.s_deflate_rle + 0x90)%Z).
Definition Z_RLE_SCAN : Z := (symaddr (Symbols.Plain.s_deflate_rle + 0xd0)%Z).
Definition Z_RLE_LIT : Z := (symaddr (Symbols.Plain.s_deflate_rle + 0x16c)%Z).
Definition Z_RLE_FBA : Z := (symaddr (Symbols.Plain.s_deflate_rle + 0x1fc)%Z).
Definition Z_RLE_MATCH : Z := (symaddr (Symbols.Plain.s_deflate_rle + 0x33c)%Z).
Definition Z_RLE_TAIL : Z := (symaddr (Symbols.Plain.s_deflate_rle + 0x414)%Z).
Definition Z_RLE_FBB : Z := (symaddr (Symbols.Plain.s_deflate_rle + 0x420)%Z).
Definition Z_RLE_SYMC : Z := (symaddr (Symbols.Plain.s_deflate_rle + 0x438)%Z).
Definition Z_RLE_FBC : Z := (symaddr (Symbols.Plain.s_deflate_rle + 0x440)%Z).
Definition Z_RLE_FINB : Z := (symaddr (Symbols.Plain.s_deflate_rle + 0x4f4)%Z).
Definition Z_RLE_FINC : Z := (symaddr (Symbols.Plain.s_deflate_rle + 0x5bc)%Z).
Definition Z_RLE_EPI : Z := (symaddr (Symbols.Plain.s_deflate_rle + 0x5cc)%Z).

Definition rle_frame (L : dlay) (j0 : list byte) (r : sregs) : list cell :=
  [CB 8 j0; C8 (wz Z_LENGTH_CODE); C8 (wz (dl_As L + 2504));
   C8 (r_s11 r); C8 (r_s10 r); C8 (r_s9 r); C8 (r_s8 r); C8 (r_s7 r); C8 (r_s6 r); C8 (r_s5 r); C8 (r_s4 r);
   C8 (r_s3 r); C8 (r_s2 r); C8 (r_s1 r); C8 (r_s0 r); C8 (r_ra r)].

Definition rleR (L : dlay) (flush : Z) (r : sregs) (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x26 x28 x29 x30 x31 : word)
    : bvmap 5 word :=
  mkR x1 (wz (bv_unsigned (r_sp r) + -128)) (r_gp r) (r_tp r) x5 x6 x7 (wz (dl_As L)) (wz flush) x10 x11 x12 x13 x14 x15 x16 x17 x18 x19
      (wz 4294967295) (wz (dl_As L + 212)) (wz 259) (wz (dl_As L + 5888)) (wz 3) (wz 250) x26 (wz (symaddr (Symbols.Plain.s_crc_braid_table + 0xda0)%Z)) x28 x29 x30 x31.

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
  intros dF code. unfold RKret. intros until m'. intros (DR & DOUT & _ & (j0 & FR) & STK & MU & WM & MI). unfold rle_frame in FR. unfold Z_RLE_EPI.
  pose proof (slow_din L inp rest0 lo r me CTX m' MU) as DIN. unfold slow_W in MU.
  pose proof (sc_lo _ _ _ _ _ _ CTX) as LOsp. unfold Z_SLOW_STACK in LOsp.
  do 15 zs.
  release_frame FR STK (bv_unsigned (r_sp r)).
  apply evt_done. unfold slow_post_gen. do 14 eexists. exists m'.
  split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [exact MI|]. split; [exact STK|].
  split; [exact DR|]. split; [exact DIN| exact DOUT].
Qed.
End KIT.

(** port delta (            , rt292): as in ZL2D3.Hf_kit, W5P's [dlay_below] is the plain conjunction, so the kit's
    [below_close] goal closes by lia over its conjuncts. *)
Ltac below_close :=
  unfold dlay_below in *; repeat match goal with H : _ /\ _ |- _ => destruct H end; repeat split; lia.
