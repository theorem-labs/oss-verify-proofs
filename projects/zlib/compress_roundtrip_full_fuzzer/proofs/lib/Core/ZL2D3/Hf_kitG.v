(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2D3.Hf_kitG — deflate_huff's machine frame and continuation shapes at every deflateInit2 geometry
    (            ,           ; mmap-port's geometry template r2, ORDER-1108 row ZL2D3/Hf_kit,           s4)

    Hf_kit (live, mine) over the frozen G kit (mmap-port rtws1 by md5: Z_drepG         , Z_dkitG         ,
    Z_slow_kitG 1c0a8643): [HINVG] is [HINV] with [DREPG] + [dszG X WS HS LB] and [slow_WG]; the continuations take
    WS HS LB right after L; [huff_epiG] is [huff_epi] over [slow_ctxG] / [slow_post_genG], as Z_slow_kitG's
    [slow_epiG].  NEW. *)
(* 1.4 (                       ): the frame [huff_frameG], the register shape [hufRG] and the pcs are defined HERE, not
   imported from Hf_kit (the 1.4 base view has no Hf_kit.vo, and the 1.4 frame and register file differ). *)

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

(** 1.4 pcs of deflate_huff in the plain image (Hf_kit's, relocated: rt14v5 ZL2D3/Hf_kit.v l.31-41) *)
Definition Z_HUFF_AOUT : Z := (symaddr (Symbols.Plain.s_deflate_huff + 0x4c)%Z).
Definition Z_HUFF_HEAD : Z := (symaddr (Symbols.Plain.s_deflate_huff + 0x58)%Z).
Definition Z_HUFF_LIT : Z := (symaddr (Symbols.Plain.s_deflate_huff + 0x70)%Z).
Definition Z_HUFF_FBA : Z := (symaddr (Symbols.Plain.s_deflate_huff + 0x104)%Z).
Definition Z_HUFF_TAIL : Z := (symaddr (Symbols.Plain.s_deflate_huff + 0x1c0)%Z).
Definition Z_HUFF_FBB : Z := (symaddr (Symbols.Plain.s_deflate_huff + 0x1d0)%Z).
Definition Z_HUFF_SYMC : Z := (symaddr (Symbols.Plain.s_deflate_huff + 0x1f0)%Z).
Definition Z_HUFF_FBC : Z := (symaddr (Symbols.Plain.s_deflate_huff + 0x1f8)%Z).
Definition Z_HUFF_FINB : Z := (symaddr (Symbols.Plain.s_deflate_huff + 0x2ac)%Z).
Definition Z_HUFF_FINC : Z := (symaddr (Symbols.Plain.s_deflate_huff + 0x374)%Z).
Definition Z_HUFF_EPI : Z := (symaddr (Symbols.Plain.s_deflate_huff + 0x384)%Z).

(** 1.4 (the prologue at        ): s8 is no longer saved or used, so it holds r_s8 throughout; the frame word at sp+0
    (1.3.1: the saved s8) is no longer written. *)
Definition huff_frameG (j0 : list byte) (r : sregs) : list cell :=
  [CB 8 j0; C8 (r_s7 r); C8 (r_s6 r); C8 (r_s5 r); C8 (r_s4 r); C8 (r_s3 r); C8 (r_s2 r); C8 (r_s1 r); C8 (r_s0 r); C8 (r_ra r)].

Definition hufRG (L : dlay) (flush : Z) (r : sregs) (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x23 x28 x29 x30 x31 : word)
    : bvmap 5 word :=
  mkR x1 (wz (bv_unsigned (r_sp r) + -80)) (r_gp r) (r_tp r) x5 x6 x7 (wz (dl_As L)) (wz flush) x10 x11 x12 x13 x14 x15 x16 x17 x18 x19
      (wz 4294967295) (wz (dl_As L + 5888)) (wz (dl_As L + 212)) x23 (r_s8 r) (r_s9 r) (r_s10 r) (r_s11 r) x28 x29 x30 x31.

Definition HINVG (L : dlay) (WS HS LB : Z) (rest0 : list byte) (lo : Z) (r : sregs) (me : mem) (X : deflate_state)
    (m : mem) : Prop :=
  DREPG m L X /\ dszG X WS HS LB /\ dout m L rest0 (ds_strm X) /\ Box (length (cs_out_rev (ds_strm X)) <= length rest0)%nat
  /\ (exists j0, rw_cells psegs m (bv_unsigned (r_sp r) + -80) (huff_frameG j0 r))
  /\ stk psegs m lo (bv_unsigned (r_sp r) + -80)
  /\ munch (slow_WG L WS HS LB rest0 lo r) me m /\ wmono psegs me m /\ mem_inv psegs m.

(** the loop's points, the fixed registers held *)
Definition HKG (L : dlay) (WS HS LB : Z) (flush : Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word)
    (fc : bv 32) (me : mem) (Q : machine_state -> Prop) (pc : Z) (X : deflate_state) : Prop :=
  forall (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y23 y28 y29 y30 y31 : word) (m' : mem),
    HINVG L WS HS LB rest0 lo r me X m' ->
    evt psegs Q (MS (hufRG L flush r y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y23 y28 y29 y30 y31) F (wz pc) fc None m' (seg_rom psegs)).

(** the in-loop flush site: a0 holds the new strstart *)
Definition HKAG (L : dlay) (WS HS LB : Z) (flush : Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word)
    (fc : bv 32) (me : mem) (Q : machine_state -> Prop) (X : deflate_state) : Prop :=
  forall (y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y18 y19 y23 y28 y29 y30 y31 : word) (m' : mem),
    HINVG L WS HS LB rest0 lo r me X m' ->
    evt psegs Q (MS (hufRG L flush r y1 y5 y6 y7 (wz (ds_strstart X)) y11 y12 y13 y14 y15 y16 y17 y18 y19 y23 y28 y29 y30 y31)
                    F (wz Z_HUFF_FBA) fc None m' (seg_rom psegs)).

(** after the tail's flush blocks: s0 and the frame only *)
Definition HKsG (L : dlay) (WS HS LB : Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32)
    (me : mem) (Q : machine_state -> Prop) (pc : Z) (X : deflate_state) : Prop :=
  forall (y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y28 y29 y30 y31 : word) (m' : mem),
    HINVG L WS HS LB rest0 lo r me X m' ->
    evt psegs Q (MS (mkR y1 (wz (bv_unsigned (r_sp r) + -80)) (r_gp r) (r_tp r) y5 y6 y7 (wz (dl_As L)) y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19
                          y20 y21 y22 y23 (r_s8 r) (r_s9 r) (r_s10 r) (r_s11 r) y28 y29 y30 y31)
                     F (wz pc) fc None m' (seg_rom psegs)).

(** the epilogue, a0 = the block state's code *)
Definition HKretG (L : dlay) (WS HS LB : Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32)
    (me : mem) (Q : machine_state -> Prop) (code : Z) (X : deflate_state) : Prop :=
  forall (y1 y5 y6 y7 y8 y9 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y28 y29 y30 y31 : word) (m' : mem),
    HINVG L WS HS LB rest0 lo r me X m' ->
    evt psegs Q (MS (mkR y1 (wz (bv_unsigned (r_sp r) + -80)) (r_gp r) (r_tp r) y5 y6 y7 y8 y9 (wz code) y11 y12 y13 y14 y15 y16 y17 y18 y19
                          y20 y21 y22 y23 (r_s8 r) (r_s9 r) (r_s10 r) (r_s11 r) y28 y29 y30 y31)
                     F (wz Z_HUFF_EPI) fc None m' (seg_rom psegs)).

Section KITG.
Variables (L : dlay) (WS HS LB : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word)
  (fc : bv 32) (me : mem).
Hypothesis CTX : slow_ctxG L WS HS LB inp rest0 lo r me.

Lemma huff_epiG : forall (dF : deflate_state) (code : Z),
  HKretG L WS HS LB rest0 lo r F fc me (slow_post_genG r F fc L WS HS LB dF code inp rest0 lo me) code dF.
Proof using L WS HS LB inp rest0 lo r F fc me CTX.
  intros dF code. unfold HKretG. intros until m'. intros (DR & SZ & DOUT & _ & (j0 & FR) & STK & MU & WM & MI).
  unfold huff_frameG in FR. unfold Z_HUFF_EPI.
  pose proof (slow_dinG L WS HS LB inp rest0 lo r me CTX m' MU) as DIN. unfold slow_WG in MU.
  pose proof (scg_lo _ _ _ _ _ _ _ _ _ CTX) as LOsp. unfold Z_SLOW_STACK in LOsp.
  do 11 zs. (* 1.4: no ld s8 *)
  release_frame FR STK (bv_unsigned (r_sp r)).
  apply evt_done. unfold slow_post_genG. do 14 eexists. exists m'.
  split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [exact MI|]. split; [exact STK|].
  split; [exact DR|]. split; [exact SZ|]. split; [exact DIN| exact DOUT].
Qed.
End KITG.
