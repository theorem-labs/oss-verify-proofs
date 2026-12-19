(** * GzR.GzReadContracts — the machine contracts of the gz read side (step c4) on the empty-file paths

    The statements of [Gz.GzContracts] (same section variables, same [gz_contract] shape) for the
    gzread.c functions the harness calls (gzread, gzfread, gzgetc / gzgetc_, gzungetc, gzgets, gzdirect,
    and gzclose_r, reached through gzclose), and for the internal functions their proofs go through
    (gz_look, gz_avail, gz_fetch, gz_read).

    Plain halts is stated under forced_only, where a read handle's file is always empty: the sealed
    mkstemp truncates it, and the one handle of a run is the read handle.  Two things say so here:
    - [rd_eof s fd], a section variable: every read on [fd] returns 0 and leaves the world alone; the
      instance gives it for the read handle's fd;
    - [gz_er f], the "empty read" invariant of the handle: [how = LOOK], or (1.4) [how = GZIP] with
      [direct = 0] and buffers allocated, after a 'G' handle's first look; [direct] is -1, 0 or 1 (1.4: a 'G'
      handle opens at -1 and gz_reset does not restore it); [avail_in = 0], [eof] is 0 or 1, bytes pushed back
      by gzungetc end at the end of [out], [size] is 0 or [want], the error is Z_OK, Z_MEM_ERROR, Z_DATA_ERROR
      or (1.4) Z_BUF_ERROR (with no message for Z_MEM_ERROR: [msg_ok]), the stream holds an inflate state
      exactly when [size <> 0], and (1.4) [junk] is -1 or 0.  Under it gz_look's COPY arm and gzungetc's
      slide never run; 1.4's gz_look 'G' arm and gz_decomp's end-of-input arm do.
    The internal contracts take [gz_er] and give it back; the API contracts take and give back
    pc-deflate's [GzContracts.api_ok] (its read part is [gz_er]) with [gz_step]. All keep [rd_eof] for the fd.
    General contracts (any file content) are the #1716 add-on (                         ). *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Step Arr FP Frame.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzLib GzRead GzClose GzRel GzContracts.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).

Section Er.
Context {ptr DS IS : Type}.
Local Notation G := (gzst ptr DS IS).

(** The "empty read" invariant of a read handle.  1.4 (pc-inflate 2026-11-07, matching          's er_api, TL 05:39Z
    s3): slot 1 is how LOOK or GZIP (GZIP with direct 0 and buffers), slot 2 is direct -1, 0 or 1, slot 9 admits
    Z_BUF_ERROR; APPENDED: junk -1 or 0.  Every other conjunct and every position is r4's. *)
Definition gz_er (f : option G) : Prop :=
  forall g, f = Some g -> g_mode g = GZ_READ ->
    (g_how g = LOOK \/ (g_how g = GZIP /\ g_direct g = 0 /\ g_size g <> 0))
    /\ (g_direct g = -1 \/ g_direct g = 0 \/ g_direct g = 1)
    /\ s_ain (g_strm g) = 0 /\ (g_eof g = 0 \/ g_eof g = 1)
    /\ (x_have (g_x g) <> 0 -> x_next (g_x g) + x_have (g_x g) = 2 * g_size g)
    /\ (g_size g = 0 \/ g_size g = g_want g) /\ 0 < g_want g < 2 ^ 30 /\ 0 <= g_fd g
    /\ (g_err g = Z_OK \/ g_err g = Z_MEM_ERROR \/ g_err g = Z_DATA_ERROR \/ g_err g = Z_BUF_ERROR)
    /\ (g_size g = 0 -> s_z (g_strm g) = ZNone)
    /\ (g_size g <> 0 -> exists i, s_z (g_strm g) = ZInf i)
    /\ msg_ok g
    /\ Forall (fun c => 0 <= c < 256) (b_data (g_out g))
    /\ (g_junk g = -1 \/ g_junk g = 0)
    (* 1.4, slot 15 APPENDED with er_api's (       's draft for pc-inflate, 2026-11-07, TL 06:15Z s2) *)
    /\ (g_err g = Z_BUF_ERROR -> g_eof g = 1 /\ g_how g = GZIP)
    (* 1.4, slot 16 APPENDED with er_api's ((R),        's draft, 2026-11-07): no stall on a read handle *)
    /\ g_again g = 0.

(** [gz_er] is the read part of [GzContracts.api_ok] ([er_api], per handle). *)
Lemma gz_er_api : forall f : option G, gz_er f <-> forall g, f = Some g -> er_api g.
Proof. intros f. split; intros H g E; exact (H g E). Qed.

Lemma api_er : forall f : option G, api_ok f -> gz_er f.
Proof. intros f H g E. exact (proj2 (proj2 (H g E))). Qed.

(** The position, the pending seek, the skip, the bytes pending and the fd are [g]'s ([gz_used] is). *)
Definition same_pos (g g' : G) : Prop :=
  x_pos (g_x g') = x_pos (g_x g) /\ g_seek g' = g_seek g /\ g_skip g' = g_skip g /\ x_have (g_x g') = x_have (g_x g)
  /\ g_fd g' = g_fd g.

Lemma same_pos_refl : forall g : G, same_pos g g.
Proof. intros g. split; [reflexivity| split; [reflexivity| split; [reflexivity| split; reflexivity]]]. Qed.

Lemma same_pos_trans : forall g1 g2 g3 : G, same_pos g1 g2 -> same_pos g2 g3 -> same_pos g1 g3.
Proof.
  intros g1 g2 g3 (E1 & E2 & E3 & E4 & E5) (F1 & F2 & F3 & F4 & F5).
  split; [congruence| split; [congruence| split; [congruence| split; congruence]]].
Qed.

Lemma same_pos_used : forall g g' : G, same_pos g g' -> gz_used g' = gz_used g.
Proof. intros g g' (E1 & E2 & E3 & _). unfold gz_used. rewrite E1, E2, E3. reflexivity. Qed.

Lemma same_pos_have : forall g g' : G, same_pos g g' -> x_have (g_x g') = x_have (g_x g).
Proof. intros g g' (_ & _ & _ & E & _). exact E. Qed.

Lemma same_pos_fd : forall g g' : G, same_pos g g' -> g_fd g' = g_fd g.
Proof. intros g g' (_ & _ & _ & _ & E). exact E. Qed.

(** A gz_avail / gz_look / gz_fetch result: 0 with the buffers allocated, or -1 with a fatal error in the
    state (gzungetc ignores gz_look's result and tests the error instead). *)
Definition look_res (r : G * Z) : Prop :=
  (snd r = 0 -> g_size (fst r) <> 0) /\ (snd r = -1 -> g_err (fst r) <> Z_OK /\ g_err (fst r) <> Z_BUF_ERROR).

(** gz_avail leaves [out], next_out / avail_out and how alone, and its 0 comes at the end of the file (
    2026-11-07, as GzReadContractsG's [avail_keep]: gz_decomp's end-of-input arm sets [x.have] from avail_out after
    gz_avail, and its 0 is at eof). *)
Definition avail_keepP (g : G) (r : G * Z) : Prop :=
  g_out (fst r) = g_out g /\ s_nout (g_strm (fst r)) = s_nout (g_strm g)
  /\ s_aout (g_strm (fst r)) = s_aout (g_strm g) /\ g_how (fst r) = g_how g /\ (snd r = 0 -> g_eof (fst r) = 1).

End Er.

Section ReadContracts.
Variable segs : list Segment.
Context {St ptr DS IS Cl : Type}.
Local Notation G := (gzst ptr DS IS).
Variable gops : gz_ops (@M St) ptr DS IS.
Variable gfuel : nat.
Variable pc_of : gz_fn -> Z.
Variable stack_of : gz_fn -> Z.
Variable addr : ptr -> Z.
Variable zrd : bool -> mem -> Z -> DS -> Prop.
Variable zri : mem -> Z -> IS -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : IS -> Z).
Variables (dblocks : DS -> list (ptr * Z)) (iblocks : IS -> list (ptr * Z)).
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
(** The file behind [fd] reads as at its end: every read returns 0 and changes nothing. *)
Variable rd_eof : St -> Z -> Prop.

Local Notation gzc := (gz_contract segs pc_of stack_of dblocks iblocks env frame).
Local Notation atf := (at_file segs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation gzh := (gzf segs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).

(** A read handle's file reads as empty. *)
Definition rd_ok (f : option G) (s : St) : Prop :=
  forall g, f = Some g -> g_mode g = GZ_READ -> rd_eof s (g_fd g).

(** The handle after the call: at [file] if it survives, the empty-read invariant, its file still empty. *)
Definition rd_after (file : Z) (f' : option G) (s' : St) (m' : mem) : Prop :=
  match f' with Some _ => gzh s' m' file f' | None => True end /\ gz_er f' /\ rd_ok f' s'.

(** The caller's buffer [Bf] of [n] bytes: its own, readable and writable (memcpy reads what it
    overwrites). *)
Definition rd_buf (c : Cl) (s : St) (m : mem) (sp : word) (Bf n : Z) : Prop :=
  0 < Bf /\ Bf + n < 2 ^ 63 /\ client c s sp Bf n
  /\ exists bs : list byte, Z.of_nat (length bs) = n /\ u8arr segs m Bf bs.

(** After the call the caller's buffer is still an array of its [n] bytes (readable and writable), so a
    caller that pops a stack cell gets its stack back. *)
Definition rd_arr (m : mem) (Bf n : Z) : Prop :=
  exists bs : list byte, Z.of_nat (length bs) = n /\ u8arr segs m Bf bs.

(* ------------------------------------------------------------------------- *)
(* The API                                                                   *)
(* ------------------------------------------------------------------------- *)

(** The API statements take pc-deflate's handle invariant [GzContracts.api_ok] (its read part is [gz_er],
    per handle: [api_er]) and give it back with [gz_step] (so the harness carries [gz_room]), in
    [GzContracts.res_api]'s shape where the C result is an int. *)
Local Notation rapi := (res_api segs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).

(** gzread(file, buf, len), [len] below 2^31 (the harness: 0..255): the C result in a0, the bytes
    read at [buf]. *)
Definition gzread_stmt : Prop :=
  forall (f : option G) (file Bf len : Z),
  0 <= len < 2 ^ 31 -> api_ok f -> gz_room f len ->
  gzc FGzread f (gzread gops gfuel f len) [(Bf, Bf + len)] (fun r => fst (fst r))
    (fun c s m sp a0 a1 a2 _ _ _ _ _ => atf f file s m a0 /\ a1 = wz Bf /\ a2 = wz len /\ rd_buf c s m sp Bf len
                                        /\ rd_ok f s)
    (fun r s' m' a0' => rapi f len file (fst r) s' m' a0' /\ rd_ok (fst (fst r)) s'
                        /\ bytes_at segs m' Bf (gz_bytes (snd r)) /\ rd_arr m' Bf len).

(** gzfread(buf, size, nitems, file), [size * nitems] below 2^31 (the harness: at most 255 * 255). *)
Definition gzfread_stmt : Prop :=
  forall (f : option G) (file Bf size nitems : Z),
  0 <= size < 2 ^ 31 -> 0 <= nitems < 2 ^ 31 -> size * nitems < 2 ^ 31 -> api_ok f -> gz_room f (size * nitems) ->
  gzc FGzfread f (gzfread gops gfuel size nitems f) [(Bf, Bf + size * nitems)] (fun r => fst (fst r))
    (fun c s m sp a0 a1 a2 a3 _ _ _ _ => a0 = wz Bf /\ a1 = wz size /\ a2 = wz nitems /\ atf f file s m a3
                                         /\ rd_buf c s m sp Bf (size * nitems) /\ rd_ok f s)
    (fun r s' m' a0' => rapi f (size * nitems) file (fst r) s' m' a0' /\ rd_ok (fst (fst r)) s'
                        /\ bytes_at segs m' Bf (gz_bytes (snd r)) /\ rd_arr m' Bf (size * nitems)).

(** gzgetc(file) and gzgetc_ (the same code at two addresses). *)
Definition gzgetc_at_stmt (fn : gz_fn) : Prop :=
  forall (f : option G) (file : Z),
  api_ok f -> gz_room f 1 ->
  gzc fn f (gzgetc gops gfuel f) [] fst
    (fun _ s m _ a0 _ _ _ _ _ _ _ => atf f file s m a0 /\ rd_ok f s)
    (fun r s' m' a0' => rapi f 1 file r s' m' a0' /\ rd_ok (fst r) s').

Definition gzgetc_stmt : Prop := gzgetc_at_stmt FGzgetc.
Definition gzgetc__stmt : Prop := gzgetc_at_stmt FGzgetc_.

(** gzungetc(c, file), [c] a C int (the harness: a byte).  It lowers [x.pos] by one, so it takes the lower
    room too. *)
Definition gzungetc_stmt : Prop :=
  forall (f : option G) (file c : Z),
  in_int c -> api_ok f -> gz_room f 0 -> (forall g, f = Some g -> - POS_MAX < x_pos (g_x g)) ->
  gzc FGzungetc f (gzungetc gops gfuel c f) [] fst
    (fun _ s m _ a0 a1 _ _ _ _ _ _ => a0 = gzw c /\ atf f file s m a1 /\ rd_ok f s)
    (fun r s' m' a0' => rapi f 0 file r s' m' a0' /\ rd_ok (fst r) s').

(** gzgets(file, buf, len), [len] a C int (the harness: 0..255): NULL, or [buf] holding the bytes read
    and a NUL. *)
Definition gzgets_stmt : Prop :=
  forall (f : option G) (file Bf len : Z),
  in_int len -> api_ok f -> gz_room f (Z.max len 0) ->
  gzc FGzgets f (gzgets gops gfuel f len) [(Bf, Bf + Z.max len 0)] fst
    (fun c s m sp a0 a1 a2 _ _ _ _ _ => atf f file s m a0 /\ a1 = wz Bf /\ a2 = gzw len
                                        /\ rd_buf c s m sp Bf (Z.max len 0) /\ rd_ok f s)
    (fun r s' m' a0' => match fst r with Some _ => gzh s' m' file (fst r) | None => True end
                        /\ gz_step f (fst r) (Z.max len 0) /\ api_ok (fst r) /\ rd_ok (fst r) s'
                        /\ match snd r with
                           | None => a0' = wz 0
                           | Some bs => a0' = wz Bf /\ bytes_at segs m' Bf (gz_bytes (bs ++ [0]))
                           end
                        /\ rd_arr m' Bf (Z.max len 0)).

(** gzdirect(file). *)
Definition gzdirect_stmt : Prop :=
  forall (f : option G) (file : Z),
  api_ok f ->
  gzc FGzdirect f (gzdirect gops gfuel f) [] fst
    (fun _ s m _ a0 _ _ _ _ _ _ _ => atf f file s m a0 /\ rd_ok f s)
    (fun r s' m' a0' => rapi f 0 file r s' m' a0' /\ rd_ok (fst r) s').

(** gzclose_r(file) (reached through gzclose): a read handle is gone; NULL or a write handle gets
    Z_STREAM_ERROR and stays. *)
Definition gzclose_r_stmt : Prop :=
  forall (f : option G) (file : Z),
  api_ok f ->
  gzc FGzclose_r f (gzclose_r gops f) [] fst
    (fun _ s m _ a0 _ _ _ _ _ _ _ => atf f file s m a0 /\ rd_ok f s)
    (fun r s' m' a0' => a0' = gzw (snd r) /\ - 2 ^ 63 <= snd r < 2 ^ 63 /\ rd_after file (fst r) s' m'
                        /\ (forall g, f = Some g -> g_mode g = GZ_READ -> fst r = None)).

Definition c4_ok : Prop :=
  gzread_stmt /\ gzfread_stmt /\ gzgetc_stmt /\ gzgetc__stmt /\ gzungetc_stmt /\ gzgets_stmt /\ gzdirect_stmt
  /\ gzclose_r_stmt.

(* ------------------------------------------------------------------------- *)
(* The internal functions                                                    *)
(* ------------------------------------------------------------------------- *)

(** A live read handle at [file] in the empty-read state, its file empty. *)
Definition rd_live (g : G) (file : Z) (s : St) (m : mem) (a0 : word) : Prop :=
  atf (Some g) file s m a0 /\ g_mode g = GZ_READ /\ gz_er (Some g) /\ rd_ok (Some g) s.

(** An internal function's result [(g', r)]: [r] (0 or -1) in a0, the handle at [file] is [g'], still
    a read handle. *)
Definition rd_res (file : Z) (r : G * Z) (s' : St) (m' : mem) (a0' : word) : Prop :=
  a0' = gzw (snd r) /\ (snd r = 0 \/ snd r = -1) /\ g_mode (fst r) = GZ_READ
  /\ rd_after file (Some (fst r)) s' m'.

(** ... the position, the pending seek, the skip and [x.have] where [g] had them (gz_read keeps [x.pos]
    within [POS_MAX], and gzread's [gz_step] needs [gz_used]), and [look_res]. *)
Definition rd_pos (g : G) (file : Z) (r : G * Z) (s' : St) (m' : mem) (a0' : word) : Prop :=
  rd_res file r s' m' a0' /\ same_pos g (fst r) /\ look_res r.

(** gz_avail(state), called once the buffers exist. *)
Definition gz_avail_stmt : Prop :=
  forall (g : G) (file : Z),
  g_size g <> 0 ->
  gzc FGz_avail (Some g) (gz_avail gops gfuel g) [] (fun r => Some (fst r))
    (fun _ s m _ a0 _ _ _ _ _ _ _ => rd_live g file s m a0) (rd_pos g file).

(** gz_avail as gz_decomp calls it (        2026-11-07, [GzReadContractsG.gz_avail_stmtGd]'s plain twin): gz_decomp
    has set next_out / avail_out, and gz_avail writes neither, nor [out], s_nout, s_aout or how.  [gz_avail_stmt] with
    those two words in the pre and kept in the post, plus [avail_keepP]. *)
Definition gz_avail_stmtD : Prop :=
  forall (g : G) (file no ao : Z),
  g_size g <> 0 ->
  gzc FGz_avail (Some g) (gz_avail gops gfuel g) [] (fun r => Some (fst r))
    (fun _ s m _ a0 _ _ _ _ _ _ _ => rd_live g file s m a0
                                     /\ rw_cells segs m (file + GZ_OFF_STRM + 24) [C8 (wz no); C4 (wz ao)])
    (fun r s' m' a0' => rd_pos g file r s' m' a0' /\ avail_keepP g r
                        /\ rw_cells segs m' (file + GZ_OFF_STRM + 24) [C8 (wz no); C4 (wz ao)]).

(** gz_look(state), called with [how = LOOK] and [x.have = 0]. *)
Definition gz_look_stmt : Prop :=
  forall (g : G) (file : Z),
  x_have (g_x g) = 0 ->
  gzc FGz_look (Some g) (gz_look gops gfuel g) [] (fun r => Some (fst r))
    (fun _ s m _ a0 _ _ _ _ _ _ _ => rd_live g file s m a0) (rd_pos g file).

(** gz_fetch(state), called with [x.have = 0]. *)
Definition gz_fetch_stmt : Prop :=
  forall (g : G) (file : Z),
  x_have (g_x g) = 0 ->
  gzc FGz_fetch (Some g) (gz_fetch gops gfuel g) [] (fun r => Some (fst r))
    (fun _ s m _ a0 _ _ _ _ _ _ _ => rd_live g file s m a0) (rd_pos g file).

(** gz_read(state, buf, len): the bytes at [buf], the C result being their number; [len] below 2^31
    (gzread, gzfread and gzgetc never pass more).  The seek is done, the position moved by at most
    [len] past it. *)
Definition gz_read_stmt : Prop :=
  forall (g : G) (file Bf len : Z),
  0 <= len < 2 ^ 31 -> gz_room (Some g) len ->
  gzc FGz_read (Some g) (gz_read gops gfuel g len) [(Bf, Bf + len)] (fun r => Some (fst r))
    (fun c s m sp a0 a1 a2 _ _ _ _ _ => rd_live g file s m a0 /\ a1 = wz Bf /\ a2 = wz len /\ rd_buf c s m sp Bf len)
    (fun r s' m' a0' => a0' = wz (zlen (snd r)) /\ rd_after file (Some (fst r)) s' m'
                        /\ bytes_at segs m' Bf (gz_bytes (snd r))
                        /\ g_mode (fst r) = GZ_READ /\ gz_used (fst r) <= gz_used g + len /\ zlen (snd r) <= len
                        /\ rd_arr m' Bf len /\ g_fd (fst r) = g_fd g /\ x_pos (g_x g) <= x_pos (g_x (fst r))).

(** gz_read with [x.have = 0] (gzgetc's call, its buffer a cell of its own frame): on an empty file nothing
    is copied, so [buf] is not written and need not be the caller's.  1.4 (        2026-11-07): [buf] is in the
    lower half of the address space, as gz_decomp's contract wants its next_out (gz_read hands it [buf] for GZIP and a
    large len). *)
Definition gz_read0_stmt : Prop :=
  forall (g : G) (file Bf len : Z),
  0 <= len < 2 ^ 31 -> x_have (g_x g) = 0 -> 0 <= Bf < 2 ^ 63 ->
  gzc FGz_read (Some g) (gz_read gops gfuel g len) [] (fun r => Some (fst r))
    (fun _ s m _ a0 a1 a2 _ _ _ _ _ => rd_live g file s m a0 /\ a1 = wz Bf /\ a2 = wz len)
    (fun r s' m' a0' => a0' = wz 0 /\ snd r = [] /\ rd_after file (Some (fst r)) s' m'
                        /\ g_mode (fst r) = GZ_READ /\ gz_used (fst r) <= gz_used g /\ g_fd (fst r) = g_fd g
                        /\ x_pos (g_x g) <= x_pos (g_x (fst r))).

End ReadContracts.
