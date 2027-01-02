(** * GzInst.GzWrOkW — the write fd fact at GzStW (        for     ,           18:27Z / TL 18:31Z item 2; gzio row 1
      under R1 at alloc_forced_cfg; DRAFT in        's R1 twin)

    GzSt's [wr_ok] is an implication ("a write fd has room"): GzSt's write is [munr] on every other fd, so its
    write_ok_spec never meets one.  GzStW's write answers as lps does (-EBADF on a fd that writes no file; on an append
    fd -EINVAL, -EFBIG or a cut count), so [GzCallees.write_ok_spec]'s "every byte" post needs the fd to write a held
    file: [wr_okW].  Then [write_resW] writes every byte ([wr_okW_write]).  An append fd is left out on purpose: near
    lps's size cap its write is cut or refused, which no "every byte" post meets. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState Exec ITree Nodes Decode.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt GzStW.
Import ListNotations.
Local Open Scope Z_scope.

(** The fd writes (write only, at its offset) a file the state holds.           b1 (#2049): an inode always has
    bytes, so "the state holds the file" is no condition; lps's write arm tests the position ([rw_pos_einvalb]),
    so the fd's offset is below the ghost files' cap [GzSt.WFILE_MAX] (2^62). *)
Definition wr_okW (s : GSt) (fd : Z) : Prop :=
  exists p off, gfd s fd = Some (FdFileW p off) /\ bv_unsigned off < WFILE_MAX.

(** On such a fd, lps's write of fewer than 2^62 bytes writes every byte. *)
Lemma wr_okW_write : forall s fd bs, wr_okW s fd -> Z.of_nat (length bs) < 2 ^ 62 ->
  write_resW s fd bs = Some (bv_unsigned (len_word bs), write_ghost fd bs s).
Proof.
  intros s fd bs (p & off & G & F) Hl. unfold write_resW. rewrite G.
  replace (rw_pos_einvalb off (Z.of_nat (length bs))) with false; [reflexivity|].
  symmetry. unfold rw_pos_einvalb. apply Z.ltb_ge. unfold WFILE_MAX in F. lia.
Qed.

(**         (NWriteR): lps refuses no write on such a fd, so GzStW's refused arm is not taken. *)
Lemma wr_okW_noref : forall s fd n, wr_okW s fd -> wref_ghostW s fd n = None.
Proof. intros s fd n (p & off & G & F). unfold wref_ghostW. rewrite G. reflexivity. Qed.
