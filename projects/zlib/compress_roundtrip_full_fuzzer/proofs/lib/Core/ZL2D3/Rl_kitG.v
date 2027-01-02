(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2D3.Rl_kitG — deflate_rle's machine frame and continuation shapes at every deflateInit2 geometry
    (            ,           ; mmap-port's geometry template r2, ORDER-1108 row ZL2D3/Rl_kit,           s4)

    Rl_kit (live, mine) over the frozen G kit, exactly as [Hf_kitG] is Hf_kit's: [RINVG] is [RINV] with [DREPG] +
    [dszG X WS HS LB] and [slow_WG]; the continuations take WS HS LB right after L; [rle_epiG] is [rle_epi] over
    [slow_ctxG] / [slow_post_genG].  The frame, [rleRG] and the pcs are Rl_kit's (imported, unchanged).  NEW. *)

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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2D3.Rl_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_drepG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_dkitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_slow_kitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.DeflateLz ubsan_halts.Z.DeflateBlk ubsan_halts.Z.FillWinModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZL2W.RtImage.
Local Notation psegs := RtImage.rt_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

(** 1.4 (                       ; the 1.4 prologue of deflate_rle at         in the plain image): s8 = 3, s9 = 250 and
    s11 =         (an auipc; _dist_code is read as 392(s11)); sp+8 = _length_code and sp+16 = &dyn_dtree as before;
    the frame word at sp+0 is no longer written (1.3.1 kept _dist_code there).  So the G kit carries its own frame
    and register file: [rle_frameG] (a junk word j0 first) and [rleRG] (x25 is no longer free). *)
Definition Z_RLE_S11 : Z := (symaddr (Symbols.Plain.s_crc_braid_table + 0xe78)%Z).

Definition rle_frameG (L : dlay) (j0 : list byte) (r : sregs) : list cell :=
  [CB 8 j0; C8 (wz Z_LENGTH_CODE); C8 (wz (dl_As L + 2504));
   C8 (r_s11 r); C8 (r_s10 r); C8 (r_s9 r); C8 (r_s8 r); C8 (r_s7 r); C8 (r_s6 r); C8 (r_s5 r); C8 (r_s4 r);
   C8 (r_s3 r); C8 (r_s2 r); C8 (r_s1 r); C8 (r_s0 r); C8 (r_ra r)].

Definition rleRG (L : dlay) (flush : Z) (r : sregs) (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x26 x28 x29 x30 x31 : word)
    : bvmap 5 word :=
  mkR x1 (wz (bv_unsigned (r_sp r) + -128)) (r_gp r) (r_tp r) x5 x6 x7 (wz (dl_As L)) (wz flush) x10 x11 x12 x13 x14 x15 x16 x17 x18 x19
      (wz 4294967295) (wz (dl_As L + 212)) (wz 259) (wz (dl_As L + 5888)) (wz 3) (wz 250) x26 (wz Z_RLE_S11) x28 x29 x30 x31.

Definition RINVG (L : dlay) (WS HS LB : Z) (rest0 : list byte) (lo : Z) (r : sregs) (me : mem) (X : deflate_state)
    (m : mem) : Prop :=
  DREPG m L X /\ dszG X WS HS LB /\ dout m L rest0 (ds_strm X) /\ Box (length (cs_out_rev (ds_strm X)) <= length rest0)%nat
  /\ (exists j0, rw_cells psegs m (bv_unsigned (r_sp r) + -128) (rle_frameG L j0 r))
  /\ stk psegs m lo (bv_unsigned (r_sp r) + -128)
  /\ munch (slow_WG L WS HS LB rest0 lo r) me m /\ wmono psegs me m /\ mem_inv psegs m.

Definition RKG (L : dlay) (WS HS LB : Z) (flush : Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word)
    (fc : bv 32) (me : mem) (Q : machine_state -> Prop) (pc : Z) (X : deflate_state) : Prop :=
  forall (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y26 y28 y29 y30 y31 : word) (m' : mem),
    RINVG L WS HS LB rest0 lo r me X m' ->
    evt psegs Q (MS (rleRG L flush r y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y26 y28 y29 y30 y31) F (wz pc) fc None m' (seg_rom psegs)).

Definition RKLG (L : dlay) (WS HS LB : Z) (flush : Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word)
    (fc : bv 32) (me : mem) (Q : machine_state -> Prop) (X : deflate_state) : Prop :=
  forall (y1 y5 y6 y7 y12 y13 y14 y15 y16 y17 y18 y19 y26 y28 y29 y30 y31 : word) (m' : mem),
    RINVG L WS HS LB rest0 lo r me X m' ->
    evt psegs Q (MS (rleRG L flush r y1 y5 y6 y7 (wz (ds_strstart X)) (wz (ds_sym_next X)) y12 y13 y14 y15 y16 y17 y18 y19 y26 y28 y29 y30 y31)
                    F (wz Z_RLE_LIT) fc None m' (seg_rom psegs)).

Definition RKSG (L : dlay) (WS HS LB : Z) (flush : Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word)
    (fc : bv 32) (me : mem) (Q : machine_state -> Prop) (X : deflate_state) : Prop :=
  forall (y1 y5 y6 y7 y12 y13 y14 y15 y16 y17 y18 y19 y26 y28 y29 y30 y31 : word) (m' : mem),
    RINVG L WS HS LB rest0 lo r me X m' ->
    evt psegs Q (MS (rleRG L flush r y1 y5 y6 y7 (wz (ds_strstart X)) (wz (ds_lookahead X)) y12 y13 y14 y15 y16 y17 y18 y19 y26 y28 y29 y30 y31)
                    F (wz Z_RLE_SCAN) fc None m' (seg_rom psegs)).

Definition RKMG (L : dlay) (WS HS LB : Z) (flush : Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word)
    (fc : bv 32) (me : mem) (Q : machine_state -> Prop) (X : deflate_state) : Prop :=
  forall (y1 y5 y6 y7 y10 y13 y14 y15 y16 y17 y18 y19 y26 y28 y29 y30 y31 : word) (m' : mem),
    RINVG L WS HS LB rest0 lo r me X m' ->
    evt psegs Q (MS (rleRG L flush r y1 y5 y6 y7 y10 (wz (ds_sym_next X)) (wz (ds_match_length X)) y13 y14 y15 y16 y17 y18 y19 y26 y28 y29 y30 y31)
                    F (wz Z_RLE_MATCH) fc None m' (seg_rom psegs)).

Definition RKAG (L : dlay) (WS HS LB : Z) (flush : Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word)
    (fc : bv 32) (me : mem) (Q : machine_state -> Prop) (X : deflate_state) : Prop :=
  forall (y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y18 y19 y26 y28 y29 y30 y31 : word) (m' : mem),
    RINVG L WS HS LB rest0 lo r me X m' ->
    evt psegs Q (MS (rleRG L flush r y1 y5 y6 y7 (wz (ds_strstart X)) y11 y12 y13 y14 y15 y16 y17 y18 y19 y26 y28 y29 y30 y31)
                    F (wz Z_RLE_FBA) fc None m' (seg_rom psegs)).

Definition RKsG (L : dlay) (WS HS LB : Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32)
    (me : mem) (Q : machine_state -> Prop) (pc : Z) (X : deflate_state) : Prop :=
  forall (y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 : word) (m' : mem),
    RINVG L WS HS LB rest0 lo r me X m' ->
    evt psegs Q (MS (mkR y1 (wz (bv_unsigned (r_sp r) + -128)) (r_gp r) (r_tp r) y5 y6 y7 (wz (dl_As L)) y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19
                          y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
                     F (wz pc) fc None m' (seg_rom psegs)).

Definition RKretG (L : dlay) (WS HS LB : Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32)
    (me : mem) (Q : machine_state -> Prop) (code : Z) (X : deflate_state) : Prop :=
  forall (y1 y5 y6 y7 y8 y9 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 : word) (m' : mem),
    RINVG L WS HS LB rest0 lo r me X m' ->
    evt psegs Q (MS (mkR y1 (wz (bv_unsigned (r_sp r) + -128)) (r_gp r) (r_tp r) y5 y6 y7 y8 y9 (wz code) y11 y12 y13 y14 y15 y16 y17 y18 y19
                          y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
                     F (wz Z_RLE_EPI) fc None m' (seg_rom psegs)).

Section KITG.
Variables (L : dlay) (WS HS LB : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word)
  (fc : bv 32) (me : mem).
Hypothesis CTX : slow_ctxG L WS HS LB inp rest0 lo r me.

Lemma rle_epiG : forall (dF : deflate_state) (code : Z),
  RKretG L WS HS LB rest0 lo r F fc me (slow_post_genG r F fc L WS HS LB dF code inp rest0 lo me) code dF.
Proof using L WS HS LB inp rest0 lo r F fc me CTX.
  intros dF code. unfold RKretG. intros until m'. intros (DR & SZ & DOUT & _ & (j0 & FR) & STK & MU & WM & MI).
  unfold rle_frameG in FR. unfold Z_RLE_EPI.
  pose proof (slow_dinG L WS HS LB inp rest0 lo r me CTX m' MU) as DIN. unfold slow_WG in MU.
  pose proof (scg_lo _ _ _ _ _ _ _ _ _ CTX) as LOsp. unfold Z_SLOW_STACK in LOsp.
  do 15 zs.
  release_frame FR STK (bv_unsigned (r_sp r)).
  apply evt_done. unfold slow_post_genG. do 14 eexists. exists m'.
  split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [exact MI|]. split; [exact STK|].
  split; [exact DR|]. split; [exact SZ|]. split; [exact DIN| exact DOUT].
Qed.
End KITG.
