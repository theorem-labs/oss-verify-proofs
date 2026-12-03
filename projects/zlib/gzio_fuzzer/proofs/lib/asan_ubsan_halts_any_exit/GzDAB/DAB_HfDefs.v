(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Cells Frame.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Z_drep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Definition HB_ENTRY : Z := 0xa3428.
Definition HB_HEAD : Z := 0xa3534.      (* lb a0,0(s7): lookahead's shadow; the loop head *)
Definition HB_FILL : Z := 0xa3544.      (* mv a0,s0; jal fill_window *)
Definition HB_FILL_RA : Z := 0xa354c.
Definition HB_LIT : Z := 0xa355c.       (* lookahead != 0: match_length = 0, the literal tally *)
Definition HB_FBA : Z := 0xa372c.       (* sym_next == sym_end: mid-loop FLUSH_BLOCK(s, 0) *)
Definition HB_FBA_RA : Z := 0xa37c0.    (* after jal _tr_flush_block *)
Definition HB_FPA_RA : Z := 0xa37f0.    (* after jal flush_pending *)
Definition HB_FBA_J : Z := 0xa37f8.     (* ld a0,0(s0): strm, then avail_out *)
Definition HB_TAIL : Z := 0xa3910.      (* lookahead still 0 after fill_window: flush == Z_NO_FLUSH ? *)
Definition HB_BRK : Z := 0xa3918.       (* s->insert = 0 *)
Definition HB_FBC : Z := 0xa3938.       (* flush == Z_FINISH: FLUSH_BLOCK(s, 1) *)
Definition HB_FBC_RA : Z := 0xa3a34.
Definition HB_FPC_RA : Z := 0xa3a64.
Definition HB_FBC_J : Z := 0xa3a6c.
Definition HB_SYMQ : Z := 0xa399c.      (* flush != Z_FINISH: sym_next == 0 ? *)
Definition HB_FBD : Z := 0xa39b0.       (* sym_next != 0: FLUSH_BLOCK(s, 0) *)
Definition HB_FBD_RA : Z := 0xa3b0c.
Definition HB_FPD_RA : Z := 0xa3b3c.
Definition HB_FBD_J : Z := 0xa3b44.
Definition HB_RET1 : Z := 0xa3b70.      (* li a0,1 *)
Definition HB_EPI : Z := 0xa3b74.       (* the shared epilogue; a0 holds the block_state *)
Definition HB_TRAP : Z := 0xa3bb0.      (* unimp: UBSan's trap-mode handler, reached by 30 guard branches *)

(** the callees, read off the record symbol build's nm *)
Definition HB_FILL_WINDOW : Z := 0x9c8b0.
Definition HB_TR_FLUSH_BLOCK : Z := 0xaa994.
Definition HB_FLUSH_PENDING : Z := 0xa1c3c.

Definition gshB (a : Z) : Z := Z.shiftr a 3 + SHB.

Definition hufB_saved (s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra : word) : list cell :=
  [C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].

(** the 13 slots at sp+0 .. sp+96 (prologue 0xa34a8 .. 0xa3570) *)
Definition hufB_slots (L : dlay) (flush : Z) : list cell :=
  let s := dl_As L in
  [C8 (wz (Z.land (s + 160) 7 + 3)); C8 (wz (Z.land (s + 180) 7 + 3)); C8 (wz (Z.land (s + 172) 7 + 3));
   C8 (wz (Z.land (s + 5900) 7 + 3)); C8 (wz flush); C8 (wz 4294967295); C8 (wz (s + 152)); C8 (wz (s + 212));
   C8 (wz (Z.lxor (s + 212) 18446744073709551615)); C8 (wz (gshB (s + 160))); C8 (wz (s + 160)); C8 (wz (gshB (s + 96))); C8 (wz (s + 96))].

Definition FRMHB (L : dlay) (flush : Z) (s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra : word) : list cell :=
  hufB_slots L flush ++ hufB_saved s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra.

Lemma hufB_slots_len : forall L flush, length (hufB_slots L flush) = 13%nat.
Proof. reflexivity. Qed.

(** the registers at the loop head HB_HEAD: s0 = s, s1 = s+172 (strstart), s2 = SHB, s3 = gsh(s+5888), s4 = gsh(s+5900),
    s5 = s+5900 (sym_next), s6 = s+180 (lookahead), s7 = gsh(s+180), s8 = s+5888 (sym_buf), s9 = s+5904 (sym_end),
    s11 = gsh(s+172); s10 is set only inside the FLUSH arms (free at the head); x1, x3 .. x7, x10 .. x17, x28 .. x31 free *)
Definition hufRB (L : dlay) (sp : Z) (x1 gp tp x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x26 x28 x29 x30 x31 : word)
    : bvmap 5 word :=
  let s := dl_As L in
  mkR x1 (wz (sp + -208)) gp tp x5 x6 x7 (wz s) (wz (s + 172)) x10 x11 x12 x13 x14 x15 x16 x17
      (wz SHB) (wz (gshB (s + 5888))) (wz (gshB (s + 5900))) (wz (s + 5900)) (wz (s + 180)) (wz (gshB (s + 180)))
      (wz (s + 5888)) (wz (s + 5904)) x26 (wz (gshB (s + 172))) x28 x29 x30 x31.
