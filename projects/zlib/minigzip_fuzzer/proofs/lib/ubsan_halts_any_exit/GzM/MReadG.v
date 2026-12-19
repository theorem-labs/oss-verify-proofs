(** * GzM.MReadG — the read handle's invariant for a NONEMPTY GZP (       , W8 (b) weak rows item (b); DRAFT in
             's stage twin, for pc-inflate's review)

    The model's read side today is GzContracts' [er_api] (every read handle at LOOK, direct, no input pending) and
    MHandle's [h_file] read clause ([GzSt.rd_emptyb]: the fd reads an empty file).  A refused create at
    alloc_forced leaves a pre-existing GZP, so a read handle can leave LOOK.  [er_gen] is the invariant that
    survives every read-side call on any file:
    - [how] is LOOK, COPY or GZIP; COPY is direct, GZIP is not and holds an inflate state;
    - no input pending and no inflate state before the buffers are allocated ([size = 0]);
    - pending input lies in [in] ([SrcIn off], [off + avail_in <= size]); the output window in [out];
    - the error is one gz_error can set on the read side (Z_BUF_ERROR at an early end, Z_STREAM_ERROR for a
      corrupt or dictionary stream, Z_ERRNO for a failed read, besides er_api's three); so [er_gen] is HNE-3 R0's
      [GzReadContractsG.er_rd] (              , 78dde404, frozen 06:45Z) word for word;
    - [er_api]'s want / size / fd / message / byte-range facts.
    [rd_fileb] is [rd_emptyb] without "empty": the fd reads a file the ghost holds.  [er_api_gen] and
    [rd_empty_file] say the new forms are implied by the old, so the empty-file rows carry over. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase Fs State.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzContracts.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt.
Import ListNotations.
Local Open Scope Z_scope.

Section Gen.
Context {ptr DS IS : Type}.
Local Notation G := (gzst ptr DS IS).

(** The read handle's invariant at the API, for a file of any length. *)
Definition er_gen (g : G) : Prop :=
  g_mode g = GZ_READ ->
  (g_how g = LOOK \/ g_how g = COPY \/ g_how g = GZIP)
  /\ (g_how g = COPY -> g_direct g = 1)
  /\ (g_how g = GZIP -> g_direct g = 0 /\ exists i, s_z (g_strm g) = ZInf i)
  (* 1.4, in place (TL 06:15Z s2,        's draft for        ): a 'G' handle has direct -1 while at LOOK *)
  /\ (g_direct g = -1 \/ g_direct g = 0 \/ g_direct g = 1)
  /\ (g_eof g = 0 \/ g_eof g = 1)
  /\ (g_size g = 0 -> s_ain (g_strm g) = 0 /\ g_how g = LOOK)
  /\ (s_ain (g_strm g) <> 0 ->
      exists off, s_src (g_strm g) = SrcIn off /\ 0 <= off /\ off + s_ain (g_strm g) <= g_size g)
  /\ (x_have (g_x g) <> 0 -> 0 <= x_next (g_x g) /\ x_next (g_x g) + x_have (g_x g) <= 2 * g_size g)
  /\ (g_size g = 0 \/ g_size g = g_want g) /\ 0 < g_want g < 2 ^ 30 /\ 0 <= g_fd g
  /\ (g_err g = Z_OK \/ g_err g = Z_BUF_ERROR \/ g_err g = Z_MEM_ERROR \/ g_err g = Z_DATA_ERROR
      \/ g_err g = Z_STREAM_ERROR \/ g_err g = Z_ERRNO)
  /\ (g_size g = 0 -> s_z (g_strm g) = ZNone)
  /\ (g_size g <> 0 -> exists i, s_z (g_strm g) = ZInf i)
  /\ msg_ok g
  /\ Forall (fun c => 0 <= c < 256) (b_data (g_out g)).

(** Every handle [er_api] admits, [er_gen] admits (with [gz_ok]'s [0 <= x.next]): the empty-file rows carry over. *)
Lemma er_api_gen : forall g, er_api g -> gz_ok g -> er_gen g.
Proof.
  intros g H Hok M. pose proof Hok as (_ & [Hn0 _] & _).
  destruct (H M) as (HL & HD & HA & HE & HX & HS & HW & HF & HR & HZ0 & HZ1 & HM & HO & _ & _).
  (* 1.4 (er_api r5 + slot 15): how LOOK, or GZIP with direct 0 and buffers; direct -1 / 0 / 1 *)
  split; [destruct HL as [L|(L & _)]; [left; exact L| right; right; exact L]|].
  split; [intros E; exfalso; destruct HL as [L|(L & _)]; rewrite L in E; discriminate E|].
  split; [intros E; destruct HL as [L|(_ & D0 & Sz)]; [rewrite L in E; discriminate E|];
          split; [exact D0| exact (HZ1 Sz)]|].
  split; [exact HD|].
  split; [exact HE|].
  split; [intros S0; split; [exact HA|]; destruct HL as [L|(_ & _ & Sz)]; [exact L| contradiction]|].
  split; [intros N; contradiction|].
  split; [intros N; specialize (HX N); split; lia|].
  split; [exact HS|]. split; [exact HW|]. split; [exact HF|].
  split; [destruct HR as [R|[R|[R|R]]];
          [left| right; right; left| right; right; right; left| right; left]; exact R|].
  split; [exact HZ0|]. split; [exact HZ1|]. split; [exact HM| exact HO].
Qed.
End Gen.

(** [fd] reads a file (GzSt's [rd_emptyb] without "empty").  #2049 (         p6g3): a read fd holds an inode, and
    an inode always has bytes ([Fs.fs_ino_data]), so "the ghost holds the file" is just "the fd reads a file". *)
Definition rd_fileb (s : GSt) (fd : Z) : bool :=
  match gfd s fd with
  | Some (FdFile _ _) => true
  | _ => false
  end.

Lemma rd_empty_file : forall s fd, rd_emptyb s fd = true -> rd_fileb s fd = true.
Proof.
  intros s fd. unfold rd_emptyb, rd_fileb.
  destruct (gfd s fd) as [e|]; [|discriminate]. destruct e; try discriminate. intros _. reflexivity.
Qed.

(** ** The read frame for a nonempty GZP

    GzSt's [rd_eof] (a read fd's file is empty) is the file part of every call's frame ([ghost_keep]) and the gz
    contracts' parameter.  A read open of a nonempty file breaks it.  [rd_file] keeps only "the fd reads a file";
    [rd_keep] says a call leaves the bytes of the inode that a read fd still holds at the same entry alone (offsets
    move); [ghost_keepG] is [ghost_keep] with [rd_keep] for its read half.  In the empty-file world the old
    forms give the new ones ([rd_eof_file], [ghost_keep_G]).  #2049: an inode's bytes are total, so [rd_file]
    asks of a read fd's inode only that its bytes are its bytes; it is kept so the frames that carry it keep their
    statements. *)
Definition rd_file (s : GSt) (fd : Z) : Prop :=
  forall i off, gfd s fd = Some (FdFile i off) -> fs_ino_data (gs_fs s) i = fs_ino_data (gs_fs s) i.

Definition rd_keep (s s' : GSt) : Prop :=
  forall fd i off off', gfd s fd = Some (FdFile i off) -> gfd s' fd = Some (FdFile i off') ->
    fs_ino_data (gs_fs s') i = fs_ino_data (gs_fs s) i.

Definition ghost_keepG (s s' : GSt) : Prop := rd_keep s s' /\ (forall fd, wr_ok s fd -> wr_ok s' fd).

Lemma rd_eof_file : forall s fd, rd_eof s fd -> rd_file s fd.
Proof. intros s fd H i off E. reflexivity. Qed.

Lemma ghost_keep_G : forall s s', (forall fd, rd_eof s fd) -> ghost_keep s s' -> ghost_keepG s s'.
Proof.
  intros s s' Hall [R W]. split; [|exact W].
  intros fd i off off' E E'. rewrite (Hall fd i off E). exact (R fd (Hall fd) i off' E').
Qed.

Lemma ghost_keepG_refl : forall s, ghost_keepG s s.
Proof. intros s. split; [intros fd i off off' _ _; reflexivity | intros fd H; exact H]. Qed.
