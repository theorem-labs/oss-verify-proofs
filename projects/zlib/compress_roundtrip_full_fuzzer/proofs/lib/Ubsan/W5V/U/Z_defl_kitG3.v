(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * W5V.U.Z_defl_kitG3 — deflate()'s arm kit with s3 FREE, at every deflateInit2 geometry, on the UBSan round-trip
      image (                  , roots step 2).

    Why: W5V's [deflR] holds s3 = the caller's s3 ([r_s3 r]), which is right on every path W5V covers, but the UBSan
    deflate() writes s3 in its GZIP_STATE arm (                  : s3 = strm, for strm->adler = crc32(0, NULL, 0)),
    and the block code after it (        on) runs with that s3 until the epilogue reloads it.  So a point after the
    gzip header cannot be stated in W5V's shape.  This kit is the old U kit's shape (U/Z_defl_kit: x19 free, the
    GzUW donors' shape) at every geometry: [deflR3] = [deflR] with s3 a parameter, and the continuation shapes with
    y19 free.  The invariant [DINVG] (memory only) and the context are W5V's G ones.  An s3-free continuation gives
    the W5V one by y19 := r_s3 r ([DKSG3_DKSG] etc.), so W5V-shaped walks upstream of the gzip arm compose.
    [defl_epiG3] walks the epilogue for any s3 (the frame's s3 cell is reloaded).  NEW. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Image
  ubsan_halts.Lib.ZBridge ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.InitMem ubsan_halts.P.Z_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Z_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_trees_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_defl_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_slow_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_defl_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_drepG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_dkitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_defl_kitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.DeflateLz ubsan_halts.Z.DeflateBlk ubsan_halts.Z.FillWinModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZL2W.RtImageU.
Local Notation usegs := RtImageU.rtu_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Definition deflR3 (L : dlay) (flush : Z) (r : sregs)
    (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x28 x29 x30 x31 : word) : bvmap 5 word :=
  mkR x1 (wz (bv_unsigned (r_sp r) + -64)) (r_gp r) (r_tp r) x5 x6 x7 (wz (dl_As L)) (wz (dl_S L)) x10 x11 x12 x13 x14
      x15 x16 x17 (wz flush)
      x19 (r_s4 r) (r_s5 r) (r_s6 r) (r_s7 r) (r_s8 r) (r_s9 r) (r_s10 r) (r_s11 r) x28 x29 x30 x31.

Lemma deflR3_fix : forall L flush r x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31,
  deflR3 L flush r x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 (r_s3 r) x28 x29 x30 x31
  = deflR L flush r x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31.
Proof. reflexivity. Qed.

Definition DKEG3 (L : dlay) (WS HS LB : Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32)
    (me : mem) (Q : machine_state -> Prop) (w : word) (X : deflate_state) : Prop :=
  forall (y1 y5 y6 y7 y8 y9 y10 y11 y13 y14 y15 y16 y17 y18 y19 y28 y29 y30 y31 : word) (m' : mem),
    DINVG L WS HS LB rest0 lo r me X m' ->
    evt usegs Q (MS (mkR y1 (wz (bv_unsigned (r_sp r) + -64)) (r_gp r) (r_tp r) y5 y6 y7 y8 y9 y10 y11 w y13 y14 y15
                         y16 y17 y18 y19 (r_s4 r) (r_s5 r) (r_s6 r) (r_s7 r) (r_s8 r) (r_s9 r) (r_s10 r) (r_s11 r)
                         y28 y29 y30 y31) F (wz Z_DEFL_EPI) fc None m' (seg_rom usegs)).

Definition DKG3 (L : dlay) (WS HS LB : Z) (flush : Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word)
    (fc : bv 32) (me : mem) (Q : machine_state -> Prop) (pc : Z) (X : deflate_state) : Prop :=
  forall (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y19 y28 y29 y30 y31 : word) (m' : mem),
    DINVG L WS HS LB rest0 lo r me X m' ->
    evt usegs Q (MS (deflR3 L flush r y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y19 y28 y29 y30 y31)
                    F (wz pc) fc None m' (seg_rom usegs)).

Definition DKBG3 (L : dlay) (WS HS LB : Z) (flush : Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word)
    (fc : bv 32) (me : mem) (Q : machine_state -> Prop) (X : deflate_state) : Prop :=
  forall (y1 y5 y6 y7 y12 y14 y15 y16 y17 y19 y28 y29 y30 y31 : word) (m' : mem),
    DINVG L WS HS LB rest0 lo r me X m' ->
    evt usegs Q (MS (deflR3 L flush r y1 y5 y6 y7 (wz (dl_S L)) (wz flush) y12 (wz (ds_status X)) y14 y15 y16 y17 y19
                       y28 y29 y30 y31)
                    F (wz Z_DEFL_DISP) fc None m' (seg_rom usegs)).

Definition DKLG3 (L : dlay) (WS HS LB : Z) (flush : Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word)
    (fc : bv 32) (me : mem) (Q : machine_state -> Prop) (X : deflate_state) : Prop :=
  DKG3 L WS HS LB flush rest0 lo r F fc me Q Z_DEFL_LF X.

Definition DKSG3 (L : dlay) (WS HS LB : Z) (flush : Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word)
    (fc : bv 32) (me : mem) (Q : machine_state -> Prop) (pc : Z) (X : deflate_state) : Prop :=
  forall (y1 y5 y6 y7 y12 y13 y14 y15 y16 y17 y19 y28 y29 y30 y31 : word) (m' : mem),
    DINVG L WS HS LB rest0 lo r me X m' ->
    evt usegs Q (MS (deflR3 L flush r y1 y5 y6 y7 (wz (dl_S L)) (wz flush) y12 y13 y14 y15 y16 y17 y19 y28 y29 y30 y31)
                    F (wz pc) fc None m' (seg_rom usegs)).

(** an s3-free continuation is a W5V one (y19 := the caller's s3) *)
Lemma DKEG3_DKEG : forall L WS HS LB rest0 lo r F fc me Q w X,
  DKEG3 L WS HS LB rest0 lo r F fc me Q w X -> DKEG L WS HS LB rest0 lo r F fc me Q w X.
Proof. unfold DKEG3, DKEG. intros. auto. Qed.

Lemma DKG3_DKG : forall L WS HS LB flush rest0 lo r F fc me Q pc X,
  DKG3 L WS HS LB flush rest0 lo r F fc me Q pc X -> DKG L WS HS LB flush rest0 lo r F fc me Q pc X.
Proof. unfold DKG3, DKG. intros. rewrite <- deflR3_fix. auto. Qed.

Lemma DKBG3_DKBG : forall L WS HS LB flush rest0 lo r F fc me Q X,
  DKBG3 L WS HS LB flush rest0 lo r F fc me Q X -> DKBG L WS HS LB flush rest0 lo r F fc me Q X.
Proof. unfold DKBG3, DKBG. intros. rewrite <- deflR3_fix. auto. Qed.

Lemma DKLG3_DKLG : forall L WS HS LB flush rest0 lo r F fc me Q X,
  DKLG3 L WS HS LB flush rest0 lo r F fc me Q X -> DKLG L WS HS LB flush rest0 lo r F fc me Q X.
Proof. unfold DKLG3, DKLG. intros. apply DKG3_DKG. auto. Qed.

Lemma DKSG3_DKSG : forall L WS HS LB flush rest0 lo r F fc me Q pc X,
  DKSG3 L WS HS LB flush rest0 lo r F fc me Q pc X -> DKSG L WS HS LB flush rest0 lo r F fc me Q pc X.
Proof. unfold DKSG3, DKSG. intros. rewrite <- deflR3_fix. auto. Qed.

Section DKITG3.
Variables (L : dlay) (WS HS LB : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word)
  (fc : bv 32) (me : mem).
Hypothesis CTX : defl_ctxG L WS HS LB inp rest0 lo r me.

(** The UBSan epilogue at [Z_DEFL_EPI] for any s3 (it reloads s3 from the frame): [defl_epiG]'s walk. *)
Lemma defl_epiG3 : forall (dF : deflate_state) (w12 : word)
    (y1 y5 y6 y7 y8 y9 y10 y11 y13 y14 y15 y16 y17 y18 y19 y28 y29 y30 y31 : word) (m' : mem),
  DINVG L WS HS LB rest0 lo r me dF m' ->
  evt usegs (defl_post_genG r F fc L WS HS LB dF w12 inp rest0 lo me)
    (MS (mkR y1 (wz (bv_unsigned (r_sp r) + -64)) (r_gp r) (r_tp r) y5 y6 y7 y8 y9 y10 y11 w12 y13 y14 y15 y16 y17 y18
             y19 (r_s4 r) (r_s5 r) (r_s6 r) (r_s7 r) (r_s8 r) (r_s9 r) (r_s10 r) (r_s11 r) y28 y29 y30 y31)
        F (wz Z_DEFL_EPI) fc None m' (seg_rom usegs)).
Proof using L WS HS LB inp rest0 lo r F fc me CTX.
  intros until m'. intros (DR & SZ & DOUT & _ & FR & STK & MU & WM & MI). unfold defl_frame in FR. unfold Z_DEFL_EPI.
  pose proof (defl_dinG L WS HS LB inp rest0 lo r me CTX m' MU) as DIN.
  pose proof (dcg_lo _ _ _ _ _ _ _ _ _ CTX) as LOsp. unfold Z_DEFLATE_IN_STACK, Z_SLOW_STACK in LOsp.
  do 9 zs. release_frame FR STK (bv_unsigned (r_sp r)).
  zs. (* mmap-port             the 1.4 epilogue, as W5V/U/Z_defl_kitG's defl_epiG (       gfix6) *)
  apply evt_done. unfold defl_post_genG. do 14 eexists. exists m'.
  split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [exact MI|]. split; [exact STK|].
  split; [exact DR|]. split; [exact SZ|]. split; [exact DIN| exact DOUT].
Qed.
End DKITG3.
