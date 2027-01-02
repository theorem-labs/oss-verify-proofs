(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* reloc-zl14g5 687099243cdf06cbff27c41d229b759b *)
                                                  
(** * GzW.DInit2b: deflateInit2_ between its allocations on gzio_fuzzer's image
(* reloc_lits: moved to the unpatched link (inv3) *)

    Each lemma runs from a return of zcalloc to the next call (or the return), as continuations; the calls
    themselves (zcalloc -> malloc, [GzW.ZAlloc]) are composed by the caller of these lemmas.
    - [dinit2_state] (       ): the state's allocation (1 x 5968 bytes) is NULL (Z_MEM_ERROR, nothing allocated)
      or a fresh block P.  For P: memset(P + 8, 0, 5960), then strm->state = P and the state's header fields
      (strm, status INIT_STATE, wrap 2, w_size/w_bits/w_mask, hash_size/hash_bits/hash_mask/hash_shift: the
      model's [s_setup (orc jkz) b cs 2 15 8] over the block's bytes after the memset, [jkz]), up to the window's
      allocation, zcalloc(opaque, 32768, 2) at        .
    - [dinit2_win] (       ): state->window = the result, up to the prev's allocation, zcalloc(opaque, 32768, 2).
    - [dinit2_prev] (       ): state->prev = the result, up to the head's allocation, zcalloc(opaque, 32768, 2).
    - [dinit2_head] (       ): state->head = the result, lit_bufsize = 16384 and high_water = 0, up to the
      pending buffer's allocation, zcalloc(opaque, 16384, 4).
    The window/prev/head results are not tested until all four are in.  The state block is read through
    [GzW.DInitKit]'s recast: its first 212 bytes ([dinit_A]) and its last 87 ([dinit_D0] / [dinit_D1]) as
    cells; the bytes between are not touched here.

    1.4 (       ,           ): the state is 5968 bytes and deflateInit2_ zeroes it past byte 8 (memset) right
    after the zalloc, so the recast runs on [jkz jks] (the block's first 8 bytes, then zeros) at the memory just
    after the memset, which [dinit2_state]'s continuation names ([mz]) with the block's cells there and the
    middle bytes' agreement since; gzhead is no longer stored (the memset left it 0); the frame's bottom slot
    keeps s8; each epilogue restores s8 (one more load); the memset clobbers the temporaries, so the success
    continuation takes them anew. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Image
  ubsan_halts.Lib.ZBridge ubsan_halts.Lib.Arr ubsan_halts.Lib.Cells.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.InitMem ubsan_halts.P.Z_kit
  Core.P.Z_dview Core.P.Z_drep Core.P.Z_dkit Core.P.Z_defl_kit Core.P.F_memset.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZProg ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.DeflateLz ubsan_halts.Z.Deflate ubsan_halts.Z.RefDeflateInitLib
  ubsan_halts.Z.FillWinModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.GzW.DInit2 Core.GzW.DInitKit.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

(** 1.4: the state block's bytes after deflateInit2_'s memset(s + 8, 0, 5960) *)
Definition jkz (jks : list byte) : list byte := sub jks (Z.to_nat 0) (Z.to_nat 8) ++ repeat (Z_to_bv 8 0) (Z.to_nat 5960).

Lemma jkz_zero : forall jks, length jks = Z.to_nat 5968 ->
  forall k, 8 <= Z.of_nat k < 5968 -> nth k (jkz jks) (Z_to_bv 8 0) = Z_to_bv 8 0.
Proof.
  intros jks LJ k Hk. unfold jkz. rewrite app_nth2.
  - apply nth_repeat.
  - rewrite sub_length; [lia| lia].
Qed.

Lemma jkz_length : forall jks, length jks = Z.to_nat 5968 -> length (jkz jks) = Z.to_nat 5968.
Proof. intros jks LJ. unfold jkz. rewrite length_app, repeat_length, sub_length; lia. Qed.

(** the state's first 212 bytes once its header fields are set, with the window/prev/head pointer words *)
Definition dinit_A (S : Z) (jks : list byte) (b : blk) (cs : cstrm) (pW pP pH : word) : list cell :=
  dsA_raw (wz S) (jw jks 16) (jw jks 32) (wz 0) pW pP pH (s_setup (orc jks) b cs 2 15 8)
          (jp jks 12 4) (jp jks 52 4) (jp jks 73 3) (jp jks 92 4) (jp jks 148 4).

(** the state's last 87 bytes: as the memset left them, then with lit_bufsize = 16384 and high_water = 0 *)
Definition dinit_D0 (jks : list byte) (b : blk) (cs : cstrm) : list cell :=
  dsD_raw (jw jks 5888) (ds_of_oracle (orc jks) b cs) (jp jks 5881 7) (jp jks 5908 4) (jp jks 5938 2) (jp jks 5944 4) (jp jks 5960 4).
Definition dinit_D1 (jks : list byte) (b : blk) (cs : cstrm) : list cell :=
  dsD_raw (jw jks 5888) (s_lbs (s_setup (orc jks) b cs 2 15 8) 8) (jp jks 5881 7) (jp jks 5908 4) (jp jks 5938 2)
          (jp jks 5944 4) (jp jks 5960 4).

(** the state's first 212 bytes on the Z_MEM_ERROR path: pending_buf (a pointer word) and its size 65536 stored,
    status FINISH_STATE (666) *)
Definition dsA_rawx (pS pPB pPO pGZ pW pP pH : word) (st pbs : Z) (s : deflate_state) (h1 h2 h3 h4 h5 : list byte)
    : list cell :=
  [C8 pS; C4 (wz st); CB 4 h1; C8 pPB; C8 (wz pbs); C8 pPO; C8 (wz (ds_pending s)); C4 (wz (ds_wrap s)); CB 4 h2;
   C8 pGZ; C8 (wz (ds_gzindex s)); C1 (Z_to_bv 8 (ds_method s)); CB 3 h3; C4 (wz (ds_last_flush s));
   C4 (wz (ds_w_size s)); C4 (wz (ds_w_bits s)); C4 (wz (ds_w_mask s)); CB 4 h4; C8 pW; C8 (wz (ds_window_size s));
   C8 pP; C8 pH; C4 (wz (ds_ins_h s)); C4 (wz (ds_hash_size s)); C4 (wz (ds_hash_bits s)); C4 (wz (ds_hash_mask s));
   C4 (wz (ds_hash_shift s)); CB 4 h5; C8 (wz (ds_block_start s)); C4 (wz (ds_match_length s));
   C4 (wz (ds_prev_match s)); C4 (wz (ds_match_available s)); C4 (wz (ds_strstart s)); C4 (wz (ds_match_start s));
   C4 (wz (ds_lookahead s)); C4 (wz (ds_prev_length s)); C4 (wz (ds_max_chain_length s));
   C4 (wz (ds_max_lazy_match s)); C4 (wz (ds_level s)); C4 (wz (ds_strategy s)); C4 (wz (ds_good_match s));
   C4 (wz (ds_nice_match s))].

Definition dinit_Af (S : Z) (jks : list byte) (b : blk) (cs : cstrm) (pB pW pP pH : word) : list cell :=
  dsA_rawx (wz S) pB (jw jks 32) (wz 0) pW pP pH 666 65536 (s_setup (orc jks) b cs 2 15 8)
           (jp jks 12 4) (jp jks 52 4) (jp jks 73 3) (jp jks 92 4) (jp jks 148 4).

(** strm->msg = ERR_MSG(Z_MEM_ERROR) ("insufficient memory", z_errmsg[6]) *)
Definition dinit_privf (P : Z) : list cell :=
  [C8 (wz 0x1055e); C8 (wz P); C8 (wz Z_ZCALLOC); C8 (wz Z_ZCFREE); C8 (wz 0)].

Lemma dinit_privf_msg : msg_ptr 6 = 0x1055e.
Proof. reflexivity. Qed.

(** the stream's private cells once strm->state = P *)
Definition dinit_priv2 (P : Z) : list cell := [C8 (wz 0); C8 (wz P); C8 (wz Z_ZCALLOC); C8 (wz Z_ZCFREE); C8 (wz 0)].


(** the facts every return point between the allocations carries *)
Section MID.
Variables (Q : machine_state -> Prop) (S lv sg lo P : Z) (jks : list byte) (b : blk) (cs : cstrm)
  (ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32).
Hypothesis HLV : 0 <= lv <= 9.
Hypothesis HSG : 0 <= sg <= 4.
Hypothesis SIMG : S + 112 <= 0x10000 \/ 0x40000 <= S.
Hypothesis S0 : 0 < S.
Hypothesis HS63 : S + 112 < 2 ^ 63.
Hypothesis LOIMG : 0x40000 <= lo.
Hypothesis LOSP : lo <= bv_unsigned sp + -80.
Hypothesis SP63 : bv_unsigned sp < 2 ^ 63.
Hypothesis SEP : S + 112 <= lo \/ bv_unsigned sp <= S.
Hypothesis PIMG : P + 5968 <= 0x10000 \/ 0x40000 <= P.
Hypothesis P0 : 0 < P.
Hypothesis PLO : P + 5968 <= lo.
Hypothesis PSEP : P + 5968 <= S \/ S + 112 <= P.

Local Notation FRC := [C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].
Local Notation regs0 rret a0 a1 a2 a3 a4 a5 a6 a7 :=
  (mkR rret (wz (bv_unsigned sp + -80)) gp tp t0 t1 t2 (wz S) (wz P) a0 a1 a2 a3 a4 a5 a6 a7
       (wz (sg mod 2 ^ 64)) (wz lv) (wz (P + 5888)) (wz 2) (wz 15) (wz 8) s8 s9 s10 s11 t3 t4 t5 t6).




(** the pending buffer's result is in (       ) and one of the four allocations is NULL: status FINISH_STATE,
    msg = "insufficient memory", up to the call of deflateEnd(strm) at         *)

(** deflateEnd has returned (       ): Z_MEM_ERROR *)
End MID.
