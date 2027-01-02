(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * Gz.GzRel — a gz_state in memory and the model's [gzst]

    The relation every gz-layer contract (steps c1-c4) states its pre- and postconditions with, in the
    submission-5 machine framework ([Lib.Cells], [Lib.Step.rw_cells], [Lib.Arr.u8arr]).  The layout is
    sizeof(gz_state) = 240 on riscv64 (LP64), checked against the binary's gz_open (malloc(240); its
    stores of size/want at 40/44, mode at 24, direct at 64, level/strategy at 88/92, msg at 120):

    | offset | field     | offset | field    | offset | field    |
    |--------|-----------|--------|----------|--------|----------|
    | 0      | x.have    | 48     | in       | 96     | reset    |
    | 8      | x.next    | 56     | out      | 104    | skip     |
    | 16     | x.pos     | 64     | direct   | 112    | seek     |
    | 24     | mode      | 68     | how      | 116    | err      |
    | 28     | fd        | 72     | start    | 120    | msg      |
    | 32     | path      | 80     | eof      | 128    | strm     |
    | 40     | size      | 84     | past     |        |          |
    | 44     | want      | 88/92  | level/strategy |  |          |

    and the z_stream at 128 (112 bytes): next_in, avail_in, total_in, next_out, avail_out, total_out
    (48 public bytes), then msg, state, zalloc, zfree, opaque, data_type, adler, reserved (64).

    The relation is generic in what the instance supplies: the address of an allocation handle ([addr]:
    an instance's handles carry their address; for submission 5's framework a [bptr] paired with the
    address its block got, which the model learns by an angelic pick, as it learns [gfresh]'s bytes),
    the deflate / inflate internals behind the stream ([zrd] / [zri], e.g. submission 5's [zr_d] /
    [zr_i]), their [total_in] / [total_out], and the allocations they own ([dblocks] / [iblocks]).

    [gz_allocs] lists every allocation a handle owns (the state block, [in], [out], the path, the
    message, the stream's), [gz_fp] their address intervals; [gz_rel] says they are pairwise disjoint
    and below 2^63, which is what lets a write into one of them leave the others alone.

    A field the C code has not set yet, or will reassign before reading, is existential.  The clauses
    say when each one is meaningful (they are the gz layer's invariants between calls):
    - the buffers exist once [size <> 0]; [out] only when reading or compressing (not for a
      transparent write);
    - [x.next] points into [out] under the same condition, when reading only while [x.have <> 0];
    - [start], [how], [eof], [past] matter only when reading, [reset] only when writing, [skip] only
      while a seek is pending;
    - [next_in] matters only while [avail_in <> 0], [next_out] and [avail_out] only for a compressing
      write (reading sets them before each inflate). *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase MemImageType.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Mem ubsan_halts.Lib.Cells
  ubsan_halts.Lib.Step ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Gz.GzDefs.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).

(* zlib 1.4: junk / again added, seek gone, so the z_stream starts at 136 (1.3.1: 128) *)
Definition GZ_OFF_STRM : Z := 136.
Definition ZSTREAM_PUB : Z := 48.
Definition ZSTREAM_SIZE : Z := 112.

(** Model bytes as machine bytes. *)
Definition gz_bytes (l : list Z) : list byte := map (Z_to_bv 8) l.

(** The 136 bytes of gz_state before its z_stream (zlib 1.4, gzguts.h 1.4 order).  ROUTE B (          s3 /
           s2): the words 1.4 adds that 1.3.1 had no binder for ride in [pad0], now 16 bytes:
    [0,4) the pad after x.have; [4,8) junk; [8,12) again; [12,16) the pad after err.  [head_cells] / [gz_rel]
    fill junk (when reading) and again from the model ([pad0_14]); junk stays free when writing (C never writes
    it there).  [seek] keeps its parameter but has no cell (1.4 has no seek field; the model's is a ghost), so
    every statement's text that applies gz_head / head_cells stays as it was. *)
Definition gz_head (have nxt pos mode fd path size want inp outp direct how start eof past level strategy
                    reset skip seek err msg : Z) (pad0 pad1 : list byte) : list cell :=
  [C4 (wz have); CB 4 (firstn 4 pad0); C8 (wz nxt); C8 (wz pos);
   C4 (wz mode); C4 (wz fd); C8 (wz path); C4 (wz size); C4 (wz want); C8 (wz inp); C8 (wz outp);
   C4 (wz direct); CB 4 (firstn 4 (skipn 4 pad0)); C4 (wz how); CB 4 (firstn 4 (skipn 8 pad0));
   C8 (wz start); C4 (wz eof); C4 (wz past); C4 (wz level); C4 (wz strategy);
   C4 (wz reset); CB 4 pad1; C8 (wz skip); C4 (wz err); CB 4 (firstn 4 (skipn 12 pad0)); C8 (wz msg)].

Lemma gz_head_size : forall have nxt pos mode fd path size want inp outp direct how start eof past level
                            strategy reset skip seek err msg pad0 pad1,
  cells_size (gz_head have nxt pos mode fd path size want inp outp direct how start eof past level strategy
                      reset skip seek err msg pad0 pad1) = 136%nat.
Proof. reflexivity. Qed.

(** The z_stream's public part (the same cells as submission 5's [P.Zlib_iface.zs_pub]). *)
Definition zs_head (ni ai ti no ao to : Z) (pad1 pad2 : list byte) : list cell :=
  [C8 (wz ni); C4 (wz ai); CB 4 pad1; C8 (wz ti); C8 (wz no); C4 (wz ao); CB 4 pad2; C8 (wz to)].

Lemma zs_head_size : forall ni ai ti no ao to pad1 pad2,
  cells_size (zs_head ni ai ti no ao to pad1 pad2) = Z.to_nat ZSTREAM_PUB.
Proof. reflexivity. Qed.

Section Rel.
Variable segs : list Segment.
Context {ptr DS IS : Type}.
Variable addr : ptr -> Z.
Variable zrd : bool -> (word -> option byte) -> Z -> DS -> Prop.
Variable zri : (word -> option byte) -> Z -> IS -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : IS -> Z).
Variables (dblocks : DS -> list (ptr * Z)) (iblocks : IS -> list (ptr * Z)).
Local Notation G := (gzst ptr DS IS).
Local Notation mem := (word -> option byte).

(** Pairwise disjoint intervals [lo, hi). *)
Fixpoint ivs_disjoint (W : list (Z * Z)) : Prop :=
  match W with
  | [] => True
  | iv :: W' => Forall (fun jv => snd iv <= fst jv \/ snd jv <= fst iv) W' /\ ivs_disjoint W'
  end.

Definition buf_allocs (b : gzbuf ptr) : list (ptr * Z) :=
  match b_ptr b with Some p => [(p, zlen (b_data b))] | None => [] end.

Definition z_allocs (g : G) : list (ptr * Z) :=
  match s_z (g_strm g) with ZDef d => dblocks d | ZInf i => iblocks i | ZNone => [] end.

(** The allocations the state block points to, with their sizes.  The buffers count once [size <> 0]:
    gz_init / gz_look allocate them before setting [size], and free them on failure without clearing
    the pointers (gzclose_w frees them with [size] still set, then frees the state). *)
Definition gz_owned (g : G) : list (ptr * Z) :=
  (if g_size g =? 0 then [] else buf_allocs (g_in g) ++ buf_allocs (g_out g))
  ++ (fst (g_path g), zlen (snd (g_path g)) + 1)
  :: (match g_msg g with Some (p, bs) => [(p, zlen bs + 1)] | None => [] end)
  ++ z_allocs g.

(** Every allocation the handle owns: the state block, then [gz_owned]. *)
Definition gz_allocs (g : G) : list (ptr * Z) := (g_self g, GZ_STATE_SIZE) :: gz_owned g.

(** Address intervals of allocations. *)
Definition fp_of (l : list (ptr * Z)) : list (Z * Z) :=
  map (fun pn => (addr (fst pn), addr (fst pn) + snd pn)) l.

Definition gz_fp (g : G) : list (Z * Z) := fp_of (gz_allocs g).

Definition msg_addr (g : G) : Z := match g_msg g with Some (p, _) => addr p | None => 0 end.

(** [out] (and [x.next] into it) is in use: reading, or a compressing write, once allocated. *)
Definition out_live (g : G) : Prop :=
  g_size g <> 0 /\ (g_mode g = GZ_READ \/ g_direct g = 0).

(** A compressing write past gz_init: [next_out], [avail_out] and [x.next] are live. *)
Definition comp_live (g : G) : Prop := g_size g <> 0 /\ g_mode g = GZ_WRITE /\ g_direct g = 0.

(** The pointer and scalar fields that are meaningful.  C leaves some fields unwritten in one mode
    and never reads them there (pc-inflate's review of the read side): [how], [eof] are
    written only for reading ([gz_reset]), [reset] only for writing, and (1.4) [past] in both modes; [x.next] is read only while
    [x.have <> 0] when reading (gz_look on an empty file never sets it); [avail_out] is set before
    each use when reading.  Those are pinned only where C reads them. *)
Definition gz_fields (g : G) (inp outp nxt start skip ni no how eof past rst ao : Z) : Prop :=
  (g_size g <> 0 -> exists p, b_ptr (g_in g) = Some p /\ inp = addr p)
  /\ (out_live g -> exists p, b_ptr (g_out g) = Some p /\ outp = addr p)
  /\ (out_live g -> (g_mode g = GZ_READ -> x_have (g_x g) <> 0) -> nxt = outp + x_next (g_x g))
  /\ (g_mode g = GZ_READ -> start = g_start g /\ how = g_how g /\ eof = g_eof g /\ past = g_past g)
  (* 1.4 (              ,           s2, amend path): [past] is written in both modes too (gz_reset), and gztell reads
     it on a write handle, so the writing conjunct pins it as well; the reading conjunct keeps its copy (positions
     unchanged) *)
  /\ (g_mode g <> GZ_READ -> rst = g_reset g /\ past = g_past g)
  (* 1.4: skip is always written (gz_reset, gzseek), so it is always the model's (1.3.1: only while seek) *)
  /\ skip = g_skip g
  /\ (s_ain (g_strm g) <> 0 ->
        match s_src (g_strm g) with SrcIn off => ni = inp + off | SrcUser _ _ => True end)
  /\ (comp_live g -> no = outp + s_nout (g_strm g) /\ ao = s_aout (g_strm g))
  (* 1.4 (g-residue        FINDING 3 and        amendment;                       /        YES;           s3,
            s2): a write handle's [next_in] is pinned even with no input pending, because gz_vacate (and
     gzvprintf's first, inlined vacate) tests [next_in + avail_in] whatever [avail_in] is.  It is [in + off] for the
     handle's own buffer, with [off] within it (so the 64-bit sum cannot wrap), or NULL before the first input
     (gz_init); SrcUser lives only inside gz_write.  Appended last, so destructs that end in [_] absorb it. *)
  (* P1d (g-residue       ;                       YES;           note): the size-0 half.  1.4's gz_init stores NULL to
     next_in in both modes and the model's gz_init keeps [s_src], so its exits need the entry's offset to be 0; it
     is: gz_open makes [SrcIn 0] with avail_in 0, and nothing changes either while size is 0. *)
  /\ (g_mode g = GZ_WRITE ->
        (g_size g <> 0 ->
           match s_src (g_strm g) with
           | SrcIn off => (ni = inp + off /\ 0 <= off <= zlen (b_data (g_in g)))
                          \/ (ni = 0 /\ off = 0 /\ s_ain (g_strm g) = 0)
           | SrcUser _ _ => True
           end)
        /\ (g_size g = 0 -> s_src (g_strm g) = SrcIn 0 /\ s_ain (g_strm g) = 0)).

(** The memory behind the pointers: the buffers' bytes, a caller's input still pending (readable: gz_comp only
    reads it), the path and the message (each NUL-terminated). *)
Definition gz_mem (m : mem) (g : G) (inp outp ni : Z) : Prop :=
  (g_size g <> 0 -> u8arr segs m inp (gz_bytes (b_data (g_in g))))
  /\ (out_live g -> u8arr segs m outp (gz_bytes (b_data (g_out g))))
  /\ (s_ain (g_strm g) <> 0 ->
        match s_src (g_strm g) with
        | SrcUser bs off =>
            exists ua, ni = ua + off /\ bytes_at segs m ua (gz_bytes bs)
                       /\ Forall (fun iv => ua + zlen bs <= fst iv \/ snd iv <= ua) (gz_fp g)
                       /\ 0 < ua /\ ua + zlen bs < 2 ^ 63 /\ 0 <= off /\ off + s_ain (g_strm g) <= zlen bs
        | SrcIn off => 0 <= off /\ off + s_ain (g_strm g) <= zlen (b_data (g_in g))
        end)
  /\ u8arr segs m (addr (fst (g_path g))) (gz_bytes (snd (g_path g) ++ [0]))
  /\ (forall p bs, g_msg g = Some (p, bs) -> u8arr segs m (addr p) (gz_bytes (bs ++ [0]))).

(** A write handle with no reset pending: its stream is live (not finished), since only gz_comp(Z_FINISH)
    finishes one, and it then sets [reset] ([zrd]'s flag). *)
Definition gz_live (g : G) : bool := negb (g_mode g =? GZ_READ) && (g_reset g =? 0).

Lemma gz_live_write : forall g, g_mode g = GZ_WRITE -> gz_live g = (g_reset g =? 0).
Proof. intros g E. unfold gz_live. rewrite E. reflexivity. Qed.

(** Handles of one mode whose heads hold the same reset word. *)
Lemma gz_live_fields : forall g g' inp outp nxt start skip ni no how eof past rst ao
                              inp' outp' nxt' start' skip' ni' no' how' eof' past' ao',
  gz_fields g inp outp nxt start skip ni no how eof past rst ao ->
  gz_fields g' inp' outp' nxt' start' skip' ni' no' how' eof' past' rst ao' ->
  g_mode g' = g_mode g -> gz_live g' = gz_live g.
Proof.
  intros g g' inp outp nxt start skip ni no how eof past rst ao inp' outp' nxt' start' skip' ni' no' how' eof'
         past' ao' (_ & _ & _ & _ & H & _) (_ & _ & _ & _ & H' & _) Em.
  unfold gz_live. rewrite Em. destruct (Z.eq_dec (g_mode g) GZ_READ) as [E|E].
  - rewrite E. reflexivity.
  - rewrite <- (proj1 (H E)), <- (proj1 (H' ltac:(rewrite Em; exact E))). reflexivity.
Qed.

(** 1.4 (amend path): [past] is the model's in both modes. *)
Lemma gz_fields_past : forall g inp outp nxt start skip ni no how eof past rst ao,
  gz_fields g inp outp nxt start skip ni no how eof past rst ao -> past = g_past g.
Proof.
  intros g inp outp nxt start skip ni no how eof past rst ao (_ & _ & _ & HR & HW & _).
  destruct (Z.eq_dec (g_mode g) GZ_READ) as [E|E]; [exact (proj2 (proj2 (proj2 (HR E)))) | exact (proj2 (HW E))].
Qed.

(** The stream's state and counters. *)
Definition gz_zstate (m : mem) (S : Z) (g : G) (ti to : Z) : Prop :=
  match s_z (g_strm g) with
  | ZDef d => zrd (gz_live g) m S d /\ ti = d_tin d /\ to = d_tout d
  | ZInf i => zri m S i /\ ti = i_tin i /\ to = i_tout i
  | ZNone => exists j, rw_cells segs m (S + ZSTREAM_PUB) [CB 64 j]
  end.

(** 1.4 (route B): [pad0]'s 16 bytes as gz_head lays them, with junk pinned to the model's when reading (C writes
    it only there: gz_reset, gz_look, gz_decomp) and again always (gz_reset writes it in both modes); the two pads
    and a writing handle's junk stay free. *)
Definition pad0_14 (g : G) (pad0 : list byte) : list byte :=
  firstn 4 pad0
  ++ (if g_mode g =? GZ_READ then le4 (wz (g_junk g)) else firstn 4 (skipn 4 pad0))
  ++ le4 (wz (g_again g))
  ++ firstn 4 (skipn 12 pad0).

(** The head cells of [g], with the fields C may leave unwritten given ([gz_fields] says when each
    one is pinned; 1.4: junk / again through [pad0_14]). *)
Definition head_cells (g : G) (nxt inp outp start skip how eof past rst : Z) (pad0 pad1 : list byte) : list cell :=
  gz_head (x_have (g_x g)) nxt (x_pos (g_x g)) (g_mode g) (g_fd g) (addr (fst (g_path g)))
          (g_size g) (g_want g) inp outp (g_direct g) how start eof past
          (g_level g) (g_strategy g) rst skip (g_seek g) (g_err g) (msg_addr g) (pad0_14 g pad0) pad1.

(** The message block a handle owns, if any. *)
Definition msg_allocs (g : G) : list (ptr * Z) :=
  match g_msg g with Some (p, bs) => [(p, zlen bs + 1)] | None => [] end.

(** The gz_state at address [A] is the model's [g]. *)
Definition gz_rel (m : mem) (A : Z) (g : G) : Prop :=
  exists (nxt inp outp start skip ni no ti to how eof past rst ao : Z) (pad0 pad1 p1 p2 : list byte),
    rw_cells segs m A
      (gz_head (x_have (g_x g)) nxt (x_pos (g_x g)) (g_mode g) (g_fd g) (addr (fst (g_path g)))
               (g_size g) (g_want g) inp outp (g_direct g) how start eof past
               (g_level g) (g_strategy g) rst skip (g_seek g) (g_err g) (msg_addr g) (pad0_14 g pad0) pad1)
    /\ rw_cells segs m (A + GZ_OFF_STRM) (zs_head ni (s_ain (g_strm g)) ti no ao to p1 p2)
    /\ gz_fields g inp outp nxt start skip ni no how eof past rst ao
    /\ gz_mem m g inp outp ni
    /\ gz_zstate m (A + GZ_OFF_STRM) g ti to
    /\ ivs_disjoint (gz_fp g) /\ Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gz_fp g).

(** A gzFile: NULL, or a gz_state at its handle's address. *)
Definition gzf_rel (m : mem) (file : Z) (f : option G) : Prop :=
  match f with
  | None => file = 0
  | Some g => file = addr (g_self g) /\ gz_rel m file g
  end.

End Rel.
