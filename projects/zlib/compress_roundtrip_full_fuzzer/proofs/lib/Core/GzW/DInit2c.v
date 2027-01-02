(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* reloc-zl14g5 73d3cb56d14ae6261154df403c305b0f *)
                                                  
(** * GzW.DInit2c: deflateInit2_'s success tail on gzio_fuzzer's image
(* reloc_lits: moved to the unpatched link (inv3) *)

    [dinit2_last_ok]: the four allocations are in and non-NULL (       ): pending_buf and its size, level,
    strategy, sym_buf / sym_end, method; then deflateInit2_ tail-calls deflateReset ([GzW.DReset]).  The state
    the reset leaves is the model's [dFg] (submission 5's Z/RefDeflSafeI5b: deflateInit2's state after
    deflateReset) at wrap 2 and the given level and strategy, over the five blocks ([dinitG2_of]).  This is
    submission 5's [P/Zg_dinitG_tail] machine part at wrap 2 and any strategy, without its harness layer. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Image
  ubsan_halts.Lib.ZBridge ubsan_halts.Lib.Arr ubsan_halts.Lib.Cells.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.InitMem ubsan_halts.P.Z_kit
  Core.P.Z_dview Core.P.Z_drep Core.P.Z_dkit Core.P.Z_defl_kit Core.P.Z_trees_iface Core.P.Z_tr_init.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZProg ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.DeflateLz ubsan_halts.Z.Deflate
  ubsan_halts.Z.RefDeflateInitLib ubsan_halts.Z.FillWinModel ubsan_halts.Z.RefDeflSafeI5b.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.GzW.DInit2 Core.GzW.DInitKit
  Core.GzW.DInit2b Core.GzW.DReset.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

(* ------------------------------------------------------------------------- *)
(* The model: the state before and after the reset                            *)
(* ------------------------------------------------------------------------- *)

(** the five blocks' junk oracles (state, window, prev, head, pending) *)
Definition G5 (jks jkw jkp jkh jkb : list byte) (k : N) : Z -> Z :=
  match k with 0%N => orc jks | 1%N => orc jkw | 2%N => orc jkp | 3%N => orc jkh | _ => orc jkb end.

(** deflateInit2's state after deflateReset, at wrap 2, windowBits 15, memLevel 8 *)
Definition dinitG2_of (G : N -> Z -> Z) (cs : cstrm) (lv sg : Z) : deflate_state :=
  dFg 0%N 1%N 2%N 3%N 4%N (G 0%N) (G 1%N) (G 2%N) (G 3%N) (G 4%N) cs 2 15 8 lv sg 8.

(** ... and just before it (pending_out is whatever malloc left) *)
Definition spreG2 (G : N -> Z -> Z) (cs : cstrm) (po lv sg : Z) : deflate_state :=
  set_pending_out (s_fin (S5g 0%N 1%N 2%N 3%N 4%N (G 0%N) (G 1%N) (G 2%N) (G 3%N) (G 4%N) cs 2 15 8) lv sg 8) po.

Definition s_raw2 (G : N -> Z -> Z) (cs : cstrm) : deflate_state := ds_of_oracle (G 0%N) 0%N cs.

Lemma RK0_set_po : forall s po, RK0 (set_pending_out s po) = RK0 s.
Proof. intros s po. destruct s. reflexivity. Qed.

Lemma dinitG2_state_eq : forall G cs po lv sg, LM (tr_init (RK0 (rk_wrap (spreG2 G cs po lv sg)))) = dinitG2_of G cs lv sg.
Proof.
  intros G cs po lv sg. unfold rk_wrap. cbn [ds_wrap spreG2 set_pending_out s_fin set_method set_strategy set_level set_sym_end
    S5g s_pb s_lbs s_hd s_prv s_win s_setup set_pending_buf_size set_pending_buf_blk set_pending_buf set_lit_bufsize set_high_water
    set_head_blk set_head set_prev_blk set_prev set_window_blk set_window set_hash_shift set_hash_mask set_hash_size set_hash_bits
    set_w_mask set_w_size set_w_bits set_gzhead set_wrap set_status ds_of_oracle]. cbn [Z.ltb Z.compare].
  unfold spreG2. rewrite RK0_set_po. unfold dinitG2_of.
  apply (dFg_eq 0%N 1%N 2%N 3%N 4%N (G 0%N) (G 1%N) (G 2%N) (G 3%N) (G 4%N) cs 2 15 8 lv sg 8).
Qed.

Lemma spreG2_facts : forall G cs po lv sg,
  deflateStateCheck (spreG2 G cs po lv sg) = false /\ ds_wrap (spreG2 G cs po lv sg) = 2 /\ ds_level (spreG2 G cs po lv sg) = lv
  /\ ds_w_size (spreG2 G cs po lv sg) = 32768 /\ ds_hash_size (spreG2 G cs po lv sg) = 32768.
Proof. intros. repeat split; reflexivity. Qed.

Lemma spreG2_lens : forall G cs po lv sg, dlens (spreG2 G cs po lv sg).
Proof. intros. constructor; reflexivity. Qed.

Lemma spreG2_A_cells : forall G cs po lv sg L h1 h2 h3 h4 h5,
  dsA_cells L (spreG2 G cs po lv sg) h1 h2 h3 h4 h5 =
  [C8 (wz (dl_S L)); C4 (wz INIT_STATE); CB 4 h1;
   C8 (wz (dl_Ab L)); C8 (wz 65536); C8 (wz (dl_Ab L + po));
   C8 (wz (init_u64 (G 0%N) 40 0)); C4 (wz 2); CB 4 h2; C8 (wz 0); C8 (wz (init_u64 (G 0%N) 64 0));
   C1 (Z_to_bv 8 8); CB 3 h3;
   C4 (wz (swrap32 (init_u32 (G 0%N) 76 0)));
   C4 (wz 32768); C4 (wz 15); C4 (wz 32767); CB 4 h4;
   C8 (wz (dl_Aw L)); C8 (wz (init_u64 (G 0%N) 104 0));
   C8 (wz (dl_Ap L)); C8 (wz (dl_Ah L)); C4 (wz (init_u32 (G 0%N) 128 0));
   C4 (wz 32768); C4 (wz 15); C4 (wz 32767); C4 (wz 5); CB 4 h5;
   C8 (wz (swrap64 (init_u64 (G 0%N) 152 0)));
   C4 (wz (init_u32 (G 0%N) 160 0));
   C4 (wz (init_u32 (G 0%N) 164 0));
   C4 (wz (swrap32 (init_u32 (G 0%N) 168 0)));
   C4 (wz (init_u32 (G 0%N) 172 0));
   C4 (wz (init_u32 (G 0%N) 176 0));
   C4 (wz (init_u32 (G 0%N) 180 0));
   C4 (wz (init_u32 (G 0%N) 184 0));
   C4 (wz (init_u32 (G 0%N) 188 0));
   C4 (wz (init_u32 (G 0%N) 192 0)); C4 (wz lv);
   C4 (wz sg); C4 (wz (init_u32 (G 0%N) 204 0));
   C4 (wz (swrap32 (init_u32 (G 0%N) 208 0)))].
Proof. intros. reflexivity. Qed.

(* 1.4 (       ,           ): dsD is 87 bytes; bi_used (junk h3) and slid (junk h4), each with a zero pad, around
   high_water (at 5952). *)
Lemma spreG2_D_cells : forall G cs po lv sg L h0 h1 h2 h3 h4,
  dsD_cells L (spreG2 G cs po lv sg) h0 h1 h2 h3 h4 =
  [CB 7 h0; C8 (wz (dl_Ab L + 16384));
   C4 (wz 16384); C4 (wz (init_u32 (G 0%N) 5900 0));
   C4 (wz 49149); CB 4 h1;
   C8 (wz (init_u64 (G 0%N) 5912 0));
   C8 (wz (init_u64 (G 0%N) 5920 0));
   C4 (wz (init_u32 (G 0%N) 5928 0));
   C4 (wz (init_u32 (G 0%N) 5932 0));
   C2 (wz (init_u16 (G 0%N) 5936 0)); CB 2 h2;
   C4 (wz (swrap32 (init_u32 (G 0%N) 5940 0)));
   CB 4 h3; C4 (wz 0);
   C8 (wz 0);
   CB 4 h4; C4 (wz 0)].
Proof. intros. reflexivity. Qed.

Lemma spreG2_Bi_cells : forall G cs po lv sg, dsBi_cells (spreG2 G cs po lv sg) = dsBi_cells (s_raw2 G cs).
Proof. intros. reflexivity. Qed.
Lemma spreG2_C_cells : forall G cs po lv sg, dsC_cells (spreG2 G cs po lv sg) = dsC_cells (s_raw2 G cs).
Proof. intros. reflexivity. Qed.

(* ------------------------------------------------------------------------- *)
(* The machine tail                                                          *)
(* ------------------------------------------------------------------------- *)

(** What deflateInit2_ leaves on success: the caller's registers back, the reset's footprint, a0 = Z_OK, the
    stream (public part reset, the state pointer, data_type Z_UNKNOWN, adler = crc32(0)) and the state. *)



Section TAIL.
Variables (lv sg lo : Z) (jks : list byte) (b : blk) (cs : cstrm)
  (ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32).
Hypothesis HLV : 0 <= lv <= 9.
Hypothesis HSG : 0 <= sg <= 4.
Hypothesis LOSP : lo <= bv_unsigned sp + -80.
Hypothesis SP16 : bv_unsigned sp mod 16 = 0.

(* 1.4: the frame's bottom slot keeps s8 *)
Local Notation FRC := [C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].

End TAIL.
