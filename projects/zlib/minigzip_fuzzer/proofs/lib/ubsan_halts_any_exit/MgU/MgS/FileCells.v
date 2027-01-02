(** * MgS.FileCells —         (minigzip S2, 2026-11-03): a FILE that musl's fopen made, as cells.
(* reloc_lits: moved to the unpatched link (             ) *)
(* reloc_lits: moved to the unpatched link (zl14-ubsan) *)
(* reloc_lits: moved to the unpatched link (0004-ubsan) *)

    musl 1.2's [struct _IO_FILE] (232 bytes on riscv64): flags 0, rpos 8, rend 16, close 24, wend 32, wpos 40,
    mustbezero_1 48, wbase 56, read 64, write 72, seek 80, buf 88, buf_size 96, prev 104, next 112, fd 120,
    pipe_pid 124, lockcount 128, mode 136, lock 140, lbf 144, then cookie .. locale (152 .. 232).

    [__fdopen] (0x27e08) mallocs 1264 bytes (the FILE, UNGET 8, BUFSIZ 1024), memsets the first 232, and sets
    buf = Fp + 240, buf_size 1024, fd, lbf -1, read / write / seek / close = __stdio_read / __stdio_write /
    __stdio_seek / __stdio_close, lock -1 (one thread); __ofl_add makes it the head of an empty open-file list
    (prev = next = 0).  The harness never has two FILEs open at once. *)

From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import SymAddr.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac Image.
Import ListNotations.
Open Scope Z_scope.

Definition F_STDIO_READ : Z := (symaddr Symbols.Ubsan.s___stdio_read).
Definition F_STDIO_WRITEF : Z := (symaddr Symbols.Ubsan.s___stdio_write).
Definition F_STDIO_SEEK : Z := (symaddr Symbols.Ubsan.s___stdio_seek).
Definition F_STDIO_CLOSE : Z := (symaddr Symbols.Ubsan.s___stdio_close).

(** The FILE at [Fp]: what varies is the flags, the read and write pointers, the fd, the mode (orientation), the
    lock word [lk] and lbf.  [lk] is -1 (0xffffffff) when libc.threaded was 0 at __fdopen, else 0 (memset's): the
    walks take both, since no invariant of the instance pins libc.threaded. *)
Definition ffile_cells (Fp : Z) (flags : word) (rpos rend wend wpos wbase fd : Z) (mode : word) (lk lbf : Z) : list cell :=
  [C4 flags; C4 (Z_to_bv 64 0); C8 (Z_to_bv 64 rpos); C8 (Z_to_bv 64 rend); C8 (Z_to_bv 64 F_STDIO_CLOSE);
   C8 (Z_to_bv 64 wend); C8 (Z_to_bv 64 wpos); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 wbase);
   C8 (Z_to_bv 64 F_STDIO_READ); C8 (Z_to_bv 64 F_STDIO_WRITEF); C8 (Z_to_bv 64 F_STDIO_SEEK);
   C8 (Z_to_bv 64 (Fp + 240)); C8 (Z_to_bv 64 1024); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0);
   C4 (Z_to_bv 64 fd); C4 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C4 mode; C4 (Z_to_bv 64 lk); C4 (Z_to_bv 64 lbf);
   C4 (Z_to_bv 64 0); CB 80 (repeat (Z_to_bv 8 0) 80)].

Lemma ffile_cells_size : forall Fp flags rpos rend wend wpos wbase fd mode lk lbf,
  cells_size (ffile_cells Fp flags rpos rend wend wpos wbase fd mode lk lbf) = 232%nat.
Proof. intros. reflexivity. Qed.
