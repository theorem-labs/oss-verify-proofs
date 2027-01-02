(** * GzUW.UW_Rl_defs — deflate_rle's sites, frame and loop-head registers on gzio_fuzzer's patched UBSan link
(* reloc_lits: moved to the unpatched link (             ) *)
(* reloc_lits: moved to the unpatched link (zl14-ubsan) *)
(* reloc_lits: moved to the unpatched link (0004-ubsan) *)
(* reloc_lits: moved to the unpatched link (gu-mu) *)
    (U-B2 row 15; port-design's URl_defs, 2026-10-22, taken over and renamed by               )

    deflate_rle at 0x217f0 (1556 bytes; compress's U link 0x18d78 + 0x8a78) keeps a 128-byte frame: two spilled
    values at sp+8 (s + 2504, dyn_dtree) and sp+16 (its complement, the UBSan bound of dyn_dtree's index), then
    s11 .. s0, ra at sp+24 .. sp+120 (sp+0 is not written: [fj]).  It traps (0x21e00) unless [s] is 8-aligned, and
    on each UBSan check.  The loop head 0x2187c holds s0 = s, s1 = flush, s2 = 0xffffffff, s3 = -1, s4 = s + 212
    (dyn_ltree), s5 = MAX_MATCH + 1 = 259, s6 = MIN_MATCH = 3, s7 = 1, s8 = s + 5888 (sym_buf's cell),
    s9 = ~(s + 212) (dyn_ltree's UBSan bound), s10 = -3, s11 = 250.  The sites follow the plain lineage's
    GzDA.Rl_kit: the head, the fill_window return, the run scan, the match, the literal, the in-loop flush (A), the
    tail's FINISH flush (B) and its plain flush (C), the epilogue. *)

From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import Z_kit.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.U Require Import Z_dview Z_drep Z_slow_kit.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Definition UR_ENTRY : Z := (symaddr Symbols.Ubsan.s_deflate_rle).
Definition UR_HEAD : Z := (symaddr (Symbols.Ubsan.s_deflate_rle + 0x8c)%Z).
Definition UR_FILL_RA : Z := (symaddr (Symbols.Ubsan.s_deflate_rle + 0x9c)%Z).
Definition UR_NOFILL : Z := (symaddr (Symbols.Ubsan.s_deflate_rle + 0xc0)%Z).
Definition UR_SCAN : Z := (symaddr (Symbols.Ubsan.s_deflate_rle + 0xcc)%Z).
Definition UR_MATCH : Z := (symaddr (Symbols.Ubsan.s_deflate_rle + 0x1d8)%Z).
Definition UR_LIT : Z := (symaddr (Symbols.Ubsan.s_deflate_rle + 0x304)%Z).
Definition UR_FBA : Z := (symaddr (Symbols.Ubsan.s_deflate_rle + 0x3f8)%Z).
Definition UR_FBA_RA : Z := (symaddr (Symbols.Ubsan.s_deflate_rle + 0x464)%Z).
Definition UR_FPA_RA : Z := (symaddr (Symbols.Ubsan.s_deflate_rle + 0x474)%Z).
Definition UR_NEED : Z := (symaddr (Symbols.Ubsan.s_deflate_rle + 0x490)%Z).
Definition UR_TAIL : Z := (symaddr (Symbols.Ubsan.s_deflate_rle + 0x498)%Z).
Definition UR_FBB : Z := (symaddr (Symbols.Ubsan.s_deflate_rle + 0x4a4)%Z).
Definition UR_FBC : Z := (symaddr (Symbols.Ubsan.s_deflate_rle + 0x4ec)%Z).
Definition UR_FBB_RA : Z := (symaddr (Symbols.Ubsan.s_deflate_rle + 0x550)%Z).
Definition UR_FPB_RA : Z := (symaddr (Symbols.Ubsan.s_deflate_rle + 0x560)%Z).
Definition UR_SYMC : Z := (symaddr (Symbols.Ubsan.s_deflate_rle + 0x4e4)%Z).
Definition UR_FBC_RA : Z := (symaddr (Symbols.Ubsan.s_deflate_rle + 0x5bc)%Z).
Definition UR_FPC_RA : Z := (symaddr (Symbols.Ubsan.s_deflate_rle + 0x5cc)%Z).
Definition UR_DONE : Z := (symaddr (Symbols.Ubsan.s_deflate_rle + 0x5e4)%Z).
Definition UR_EPI : Z := (symaddr (Symbols.Ubsan.s_deflate_rle + 0x5e8)%Z).
Definition UR_TRAP : Z := (symaddr (Symbols.Ubsan.s_deflate_rle + 0x624)%Z).

(** the frame from sp-128: [fj] (never written), dyn_dtree's address and its complement, then s11 .. s0, ra *)
Definition rleU_frame (L : dlay) (fj : list byte) (r : sregs) : list cell :=
  let s := dl_As L in
  [CB 8 fj; C8 (wz (s + 2504)); C8 (wz (18446744073709551615 - (s + 2504)));
   C8 (r_s11 r); C8 (r_s10 r); C8 (r_s9 r); C8 (r_s8 r); C8 (r_s7 r); C8 (r_s6 r); C8 (r_s5 r); C8 (r_s4 r);
   C8 (r_s3 r); C8 (r_s2 r); C8 (r_s1 r); C8 (r_s0 r); C8 (r_ra r)].

(** the registers at the loop head 0x2187c *)
Definition rleRU (L : dlay) (flush : Z) (r : sregs) (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31
    : word) : bvmap 5 word :=
  let s := dl_As L in
  mkR x1 (wz (bv_unsigned (r_sp r) + -128)) (r_gp r) (r_tp r) x5 x6 x7 (wz s) (wz flush) x10 x11 x12 x13 x14 x15 x16 x17
      (wz 4294967295) (wz (-1)) (wz (s + 212)) (wz 259) (wz 3) (wz 1) (wz (s + 5888))
      (wz (18446744073709551615 - (s + 212))) (wz (-3)) (wz 250) x28 x29 x30 x31.
