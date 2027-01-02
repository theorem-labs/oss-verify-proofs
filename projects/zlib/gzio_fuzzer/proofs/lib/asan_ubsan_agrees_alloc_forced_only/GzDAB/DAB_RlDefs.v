(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Cells Frame.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Z_drep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzDAB Require Import DAB_HfDefs.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Definition RB_ENTRY : Z := 0xa3d48.
Definition RB_HEAD : Z := 0xa3e3c.      (* lb a0,0(s4): lookahead's shadow; the loop head *)
Definition RB_FILL : Z := 0xa3e54.      (* lookahead < MAX_MATCH + 1 (259): jal fill_window *)
Definition RB_FILL_RA : Z := 0xa3e5c.
Definition RB_SCAN : Z := 0xa3eac.      (* match_length = 0 done, lookahead >= MIN_MATCH: strstart > 0 ? then the run scan *)
Definition RB_SCAN8 : Z := 0xa3f68.     (* the 8-way unrolled compare loop's head (a5 = 0, 8, 16, ..; a4 = strend) *)
Definition RB_SCAN_END : Z := 0xa4318.  (* the scan's join: match_length := min(MAX_MATCH - (strend - scan), lookahead) *)
Definition RB_MATCH : Z := 0xa40e8.     (* match_length >= MIN_MATCH ? -> _tr_tally_dist(s, 1, match_length - MIN_MATCH) *)
Definition RB_MATCH_T : Z := 0xa40fc.   (* the dist tally body *)
Definition RB_LIT : Z := 0xa4344.       (* the literal tally *)
Definition RB_FBA : Z := 0xa450c.       (* sym_next == sym_end: mid-loop FLUSH_BLOCK(s, 0) *)
Definition RB_FBA_RA : Z := 0xa4590.
Definition RB_FPA_RA : Z := 0xa45c0.
Definition RB_FBA_J : Z := 0xa45c8.
Definition RB_RET0 : Z := 0xa4838.      (* li a0,0: need_more *)
Definition RB_BRK : Z := 0xa4840.       (* lookahead == 0: s->insert = 0 *)
Definition RB_FBC : Z := 0xa4864.       (* flush == Z_FINISH: FLUSH_BLOCK(s, 1) *)
Definition RB_FBC_RA : Z := 0xa4958.
Definition RB_FPC_RA : Z := 0xa4988.
Definition RB_FBC_J : Z := 0xa4990.
Definition RB_SYMQ : Z := 0xa48bc.
Definition RB_FBD : Z := 0xa48d8.
Definition RB_FBD_RA : Z := 0xa4a30.
Definition RB_FPD_RA : Z := 0xa4a60.
Definition RB_FBD_J : Z := 0xa4a68.
Definition RB_RET1 : Z := 0xa4a94.
Definition RB_EPI : Z := 0xa4a98.
Definition RB_TRAP : Z := 0xa4ad4.      (* unimp: UBSan's trap-mode handler, reached by 58 guard branches *)

(** the 13 slots at sp+0 .. sp+96 (prologue 0xa3dc8 .. 0xa3e78); s+2504 = s+212 + 573*4 *)
Definition rleB_slots (L : dlay) (flush : Z) (j0 : list byte) : list cell :=
  let s := dl_As L in
  [CB 8 j0; C8 (wz (Z.land (s + 160) 7 + 3)); C8 (wz (Z.land (s + 180) 7 + 3)); C8 (wz (Z.land (s + 172) 7 + 3));
   C8 (wz 4294967295); C8 (wz (s + 2504)); C8 (wz (Z.lxor (s + 2504) 18446744073709551615)); C8 (wz (s + 152)); C8 (wz flush);
   C8 (wz (gshB (s + 160))); C8 (wz (s + 5904)); C8 (wz (s + 212)); C8 (wz (Z.lxor (s + 212) 18446744073709551615))].

Definition FRMRB (L : dlay) (flush : Z) (j0 : list byte) (s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra : word) : list cell :=
  rleB_slots L flush j0 ++ hufB_saved s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra.

Lemma rleB_slots_len : forall L flush j0, length (rleB_slots L flush j0) = 13%nat.
Proof. reflexivity. Qed.

(** the registers at the loop head RB_HEAD: s0 = s, s1 = s+172 (strstart), s2 = SHB, s3 = s+96 (window), s4 = gsh(s+180),
    s5 = s+160 (match_length), s6 = s+180 (lookahead), s7 = s+5900 (sym_next), s8 = s+5888 (sym_buf),
    s11 = gsh(s+172), t1 = -1, t2 = s+5904 (sym_end), t3 = gsh(s+160); s9 (= (s+96) >> 3 once set) and s10 are free *)
Definition rleRB (L : dlay) (sp : Z) (x1 gp tp x5 x10 x11 x12 x13 x14 x15 x16 x17 x25 x26 x29 x30 x31 : word)
    : bvmap 5 word :=
  let s := dl_As L in
  mkR x1 (wz (sp + -208)) gp tp x5 (wz (-1)) (wz (s + 5904)) (wz s) (wz (s + 172)) x10 x11 x12 x13 x14 x15 x16 x17
      (wz SHB) (wz (s + 96)) (wz (gshB (s + 180))) (wz (s + 160)) (wz (s + 180)) (wz (s + 5900))
      (wz (s + 5888)) x25 x26 (wz (gshB (s + 172))) (wz (gshB (s + 160))) x29 x30 x31.

(** the registers after a call inside a trip (fill_window at [RB_FILL_RA], and the sites it leads to): s0 .. s11 kept, with
    s9 = (s+96) >> 3 (set at 0xa3e88 on every pass of the head); t1 / t2 / t3 free (the code reloads them, 0xa3ebc .. 0xa3ed4,
    before it needs them) *)
Definition rleRBt (L : dlay) (sp : Z) (x1 gp tp x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x26 x28 x29 x30 x31 : word)
    : bvmap 5 word :=
  let s := dl_As L in
  mkR x1 (wz (sp + -208)) gp tp x5 x6 x7 (wz s) (wz (s + 172)) x10 x11 x12 x13 x14 x15 x16 x17
      (wz SHB) (wz (s + 96)) (wz (gshB (s + 180))) (wz (s + 160)) (wz (s + 180)) (wz (s + 5900))
      (wz (s + 5888)) (wz (Z.shiftr (s + 96) 3)) x26 (wz (gshB (s + 172))) x28 x29 x30 x31.
