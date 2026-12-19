(** * Mg3.MgRInv — the read handle's invariant over minigzip's gzread loop (       , minigzip S3, 2026-11-03)

    minigzip's gz_uncompress reads the .gz file [F] with gzread(49152) until 0 or -1.  The handle is in one of three
    phases ([rph g off R], [off]: the fd's offset, [R]: the bytes gzread has returned so far):
    - fresh: gzopen's handle, nothing allocated, nothing read;
    - ended: buffers allocated, how = LOOK, nothing pending in [in], the whole file read ([off = |F|]);
    - session: how = GZIP, the inflate state is [i_run] of the calls so far from [i0_of q j] (gz_look's inflateInit2
      then inflateReset), the bytes read are the bytes fed plus those pending in [in] ([added]), and the bytes returned
      plus those pending in [out] are the session's output.
    In every phase [R] followed by [out]'s pending bytes is a prefix of [x], the bytes [F] decodes to; err is Z_OK,
    Z_BUF_ERROR or Z_MEM_ERROR.

    The decode bridge has three hypotheses.
    - [r2_fit F x]: on every call sequence the gz layer can make from [i0_of q j] (fed bytes a prefix of [F], room
      in (0, 2^32), every code before the last Z_OK or Z_BUF_ERROR), the last code is Z_OK, Z_BUF_ERROR,
      Z_STREAM_END or Z_MEM_ERROR (never Z_DATA_ERROR, Z_STREAM_ERROR or Z_NEED_DICT); the output is a prefix of [x];
      at Z_STREAM_END nothing is left unread and all of [F] was fed (one member, no trailing bytes);
    - [istep_fit F]: on those call sequences, the next call consumes between 0 and all of its input and writes at
      most its room.
    - [fmagic F]: a nonempty [F] starts with the gzip magic 31 139 (inflateInit2(31) accepts nothing else). NEW. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms Inflate HarnessFacts.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzI Require Import IRealS.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt GzModelsRS.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Mg3 Require Import MgIStep MgISess MgGzLemmas.
Import ListNotations.
Open Scope Z_scope.

(** gz_look's inflate state at the magic: inflateInit2(31) on the block [q] whose bytes were [j], then inflateReset. *)
Definition i0_of (q : gptr) (j : list Z) : istate gptr :=
  gi_reset_of (let '(s, z) := init31 j in mkIState s z q None).

Definition okc (c : Z) : Prop := c = Z_OK \/ c = Z_BUF_ERROR.

Definition r2_fit (F x : list Z) : Prop :=
  forall q j ops i u codes outs,
    i_run (i0_of q j) [] ops = (i, u, codes, outs) ->
    (exists rest, F = i_fed ops ++ rest) ->
    Forall (fun o => 0 < iop_ao o < 2 ^ 32) ops ->
    Forall (fun o => iop_ao o <= 2 ^ 31) ops ->      (*         2026-11-03 (TL 23:41Z item 2): the room bound for Z1 *)
    Forall okc (removelast codes) ->
    (last codes Z_OK = Z_OK \/ last codes Z_OK = Z_BUF_ERROR \/ last codes Z_OK = Z_STREAM_END
     \/ last codes Z_OK = Z_MEM_ERROR)
    /\ (exists t, x = outs ++ t)
    /\ (last codes Z_OK = Z_STREAM_END -> u = [] /\ i_fed ops = F).

Definition istep_fit (F : list Z) : Prop :=
  forall q j ops i u codes outs o i' used outb rc msg,
    i_run (i0_of q j) [] ops = (i, u, codes, outs) ->
    (exists rest, F = i_fed (ops ++ [o]) ++ rest) ->
    Forall (fun o => 0 < iop_ao o < 2 ^ 32) (ops ++ [o]) ->
    Forall okc codes ->
    i_step i (u ++ iop_extra o) (iop_ao o) (iop_alloc o) = (i', used, outb, rc, msg) ->
    0 <= used <= zlen (u ++ iop_extra o) /\ zlen outb <= iop_ao o.

(** inflate's progress on R1's call sequences (        14:03Z, TD_gzread's loop measure; pc-inflate's R2 D): a call
    answering Z_OK consumed or wrote something, and Z_BUF_ERROR comes only with no input. *)
Definition istep_prog (F : list Z) : Prop :=
  forall q j ops i u codes outs o i' used outb rc msg,
    i_run (i0_of q j) [] ops = (i, u, codes, outs) ->
    (exists rest, F = i_fed (ops ++ [o]) ++ rest) ->
    Forall (fun o => 0 < iop_ao o < 2 ^ 32) (ops ++ [o]) ->
    Forall okc codes ->
    i_step i (u ++ iop_extra o) (iop_ao o) (iop_alloc o) = (i', used, outb, rc, msg) ->
    (rc = Z_OK -> 0 < used \/ 0 < zlen outb) /\ (rc = Z_BUF_ERROR -> u ++ iop_extra o = []).

(* zlib 1.4 (s2, 2026-11-12): gz_look goes to GZIP only on FOUR header bytes, 31 139 8 and a flags byte below 32
   (gzread.c 1.4, O1), so the premise gives four bytes where the 1.3.1 text gave the two magic bytes.  Its supplier
   (Mg3/MgR2RT.r2rt) has the stream's first four bytes, 31 139 8 0. *)
Definition fmagic (F : list Z) : Prop :=
  F <> [] -> 4 <= zlen F /\ lget F 0 = 31 /\ lget F 1 = 139 /\ lget F 2 = 8 /\ lget F 3 < 32.

Definition errok (e : Z) : Prop := e = Z_OK \/ e = Z_BUF_ERROR \/ e = Z_MEM_ERROR.

Section RInv.
Local Notation G := (gzst gptr GDS GISR).
Variable fd : Z.
Variable F x : list Z.

(** The fields every phase fixes.  zlib 1.4 (s2, 2026-11-12): [g_skip g = 0] where the 1.3.1 text had
    [g_seek g = 0] (the reading entries test state->skip; g_seek is a ghost), and APPENDED [g_again g = 0] (no read
    of the harness's file answers EAGAIN; gzread's entry test, gz_fetch and gz_decomp read [again]). *)
Definition rcommon (g : G) : Prop :=
  g_mode g = GZ_READ /\ g_fd g = fd /\ g_skip g = 0 /\ g_want g = GZBUFSIZE /\ g_again g = 0.

(** The bytes [out] holds for the caller. *)
Definition rpend (g : G) : list Z := lsub (b_data (g_out g)) (x_next (g_x g)) (x_have (g_x g)).

(** Allocated buffers. *)
Definition rbufs (g : G) : Prop :=
  g_size g = GZBUFSIZE /\ zlen (b_data (g_in g)) = GZBUFSIZE /\ zlen (b_data (g_out g)) = 2 * GZBUFSIZE
  /\ s_src (g_strm g) = SrcIn (src_off g) /\ 0 <= src_off g /\ src_off g + s_ain (g_strm g) <= GZBUFSIZE
  /\ 0 <= s_ain (g_strm g) /\ 0 <= x_next (g_x g) /\ 0 <= x_have (g_x g).

(** The session so far. *)
Definition rsess (g : G) (off : Z) (R : list Z) : Prop :=
  F <> [] /\ exists q j ops i u codes outs added,
    s_z (g_strm g) = ZInf i /\ i_run (i0_of q j) [] ops = (i, u, codes, outs)
    /\ Forall okc codes /\ Forall (fun o => 0 < iop_ao o <= 2 ^ 31) ops
    /\ in_avail g = u ++ added /\ firstn (Z.to_nat off) F = i_fed ops ++ added
    /\ R ++ rpend g = outs.

(* zlib 1.4 (s2, 2026-11-12): gz_look's first test is [direct == -1 || junk == 0].  gzopen("rb") leaves direct 1
   (auto-detect) and junk -1, which sends a fresh handle to the header test: APPENDED to [rfresh].  An ended
   handle has junk 0 (a member completed: gz_decomp's [set_junk 0]) or is the fresh pair still (an empty file):
   APPENDED to [rended]; either way gz_look finds nothing more and stays at LOOK. *)
Definition rfresh (g : G) (off : Z) (R : list Z) : Prop :=
  g_size g = 0 /\ g_how g = LOOK /\ s_ain (g_strm g) = 0 /\ x_have (g_x g) = 0 /\ 0 <= x_next (g_x g)
  /\ g_eof g = 0 /\ off = 0 /\ R = [] /\ g_junk g = -1 /\ g_direct g = 1.

Definition rended (g : G) (off : Z) (R : list Z) : Prop :=
  rbufs g /\ g_how g = LOOK /\ s_ain (g_strm g) = 0 /\ off = zlen F /\ (exists t, x = R ++ rpend g ++ t)
  /\ (exists i, s_z (g_strm g) = ZInf i) /\ (g_junk g = 0 \/ (g_junk g = -1 /\ g_direct g = 1)).

Definition rgzip (g : G) (off : Z) (R : list Z) : Prop :=
  rbufs g /\ g_how g = GZIP /\ rsess g off R /\ exists t, x = R ++ rpend g ++ t.

(** gzclose_r is defined on the handle: no buffers yet, or inflate's state is there (        12:41Z). *)
Definition rzok (g : G) : Prop := g_size g = 0 \/ exists i, s_z (g_strm g) = ZInf i.

(* zlib 1.4 (s2, 2026-11-12), a FOURTH phase.  1.4 keeps what was decompressed before a failure (O5: gz_error no
   longer clears x.have, and gz_decomp stores x.have / x.next on every path), and gzread delivers it: after an
   allocation failure inside inflate the handle has err = Z_MEM_ERROR and may still hold output for the caller.
   The session is not tracked any more; what is pending in [out] is still a prefix of what is left of [x]. *)
Definition rdead (g : G) (off : Z) (R : list Z) : Prop :=
  g_err g = Z_MEM_ERROR /\ rzok g /\ 0 <= x_next (g_x g) /\ 0 <= x_have (g_x g)
  /\ exists t, x = R ++ rpend g ++ t.

Definition rph (g : G) (off : Z) (R : list Z) : Prop :=
  rcommon g /\ errok (g_err g) /\ (rfresh g off R \/ rended g off R \/ rgzip g off R \/ rdead g off R).

Lemma rph_rzok : forall g off R, rph g off R -> rzok g.
Proof.
  intros g off R (_ & _ & [(Hs & _) | [(_ & _ & _ & _ & _ & Hz & _) | [(_ & _ & (_ & q & j & ops & i & _ & _ & _ & _ & Hz & _) & _) | (_ & Hz & _)]]]).
  - left. exact Hs.
  - right. exact Hz.
  - right. exists i. exact Hz.
  - exact Hz.
Qed.

(** The three live phases: the session is tracked (gz_fetch's loop and gz_look work on these). *)
Definition rph3 (g : G) (off : Z) (R : list Z) : Prop :=
  rcommon g /\ errok (g_err g) /\ (rfresh g off R \/ rended g off R \/ rgzip g off R).

Lemma rph3_rph : forall g off R, rph3 g off R -> rph g off R.
Proof.
  intros g off R (Hc & He & [H | [H | H]]); (split; [exact Hc|]; split; [exact He|]);
    [left; exact H| right; left; exact H| right; right; left; exact H].
Qed.

(** A handle whose err is not Z_MEM_ERROR is in a live phase. *)
Lemma rph_live : forall g off R, rph g off R -> g_err g <> Z_MEM_ERROR -> rph3 g off R.
Proof.
  intros g off R (Hc & He & [H | [H | [H | (Hm & _)]]]) Hn; [| | | contradiction];
    (split; [exact Hc|]; split; [exact He|]); [left; exact H| right; left; exact H| right; right; exact H].
Qed.

End RInv.
