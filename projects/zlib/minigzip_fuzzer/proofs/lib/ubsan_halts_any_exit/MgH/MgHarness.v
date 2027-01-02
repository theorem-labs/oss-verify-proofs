(** * MgH.MgHarness — minigzip_fuzzer's harness over the minigzip instance's state (       , minigzip S2, 2026-11-03)

    The program the harness walk follows, above the gz layer and musl's stdio, for    's 0003 r2 (harness source
    build/lib/plain/zlib-minigzip_fuzzer/minigzip_fuzzer.c, md5 5ca530fd = 0001 + 0002 + 0003 r2; it was cddb7823
    for the 0003 candidate, which left the gz handle open when fopen(IN_NAME, "wb") failed):
    LLVMFuzzerTestOneInput with error, gz_compress, gz_uncompress, file_compress and file_uncompress, as model
    functions of [M GSt] (       's shape (a),         08:48Z):
    - the gz calls are pc-deflate's reference model ([GzLib.gzopen], [GzWrite.gzwrite], [GzRead.gzread],
      [GzClose.gzclose], [GzLib.gzerror]) at an effect record [gops] (the instance takes GzOblMg's [gr_opsMg]);
    - the stdio calls are        's GzStdioMg ([mg_fopen], [mg_fread], [mg_fwrite], [mg_fclose], [mg_perror]); a
      FILE is GzStdioMg's [mfile];
    - stderr's fprintf is Spec/Stdio's [stderr_fprintf] over musl's printf pieces; unlink is    's sealed
      [__wrap_unlink] (GzStW's [g_unlinkatW] at the sealed name).
    musl's ferror is 0 on every FILE the model has (GzStdioMg: no read error arises), so its tests are not in the
    model.  snprintf / strlen / strcmp / memset only compute values the model writes as constants (the two names, the
    mode string).  The two asserts are [massert]: gz_uncompress's (a negative gzread leaves err at Z_ERRNO or
    Z_MEM_ERROR) and the read-back's (the bytes equal the input's, inside it).  That they hold is a model fact (S3),
    not part of the walk.
    The loops run on fuel; running out is [munr], which the model side shows does not happen (each round of the
    two fread loops and of the gzread loop consumes at least one byte of a file the run wrote from [d]).
    The harness's [prog] is never set (NULL), so error() and the "can't gzopen" line print "(null)" for it, as
    musl's printf does for a NULL "%s". *)

From Stdlib Require Import ZArith List Lia Bool String.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad Prelim Stdio.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzLib GzWrite GzRead GzClose.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt GzStW GzOpenMg GzStdioMg.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope mspec_scope.

(* ------------------------------------------------------------------------- *)
(* Constants                                                                 *)
(* ------------------------------------------------------------------------- *)

(** The two names, as the harness passes them (   's wrappers seal them: [sealZ]). *)
Definition IN_NAME : list Z := str "/tmp/minigzip_fuzzer.out".
Definition OUT_NAME : list Z := str "/tmp/minigzip_fuzzer.out.gz".

(** BUFLEN and BUFLENW; the input bound kMaxSize. *)
Definition MG_BUFLEN : Z := 16384.
Definition MG_BUFLENW : Z := 49152.
Definition MG_MAXSIZE : Z := 1048576.

(** musl's "%s" of a NULL pointer. *)
Definition NULL_STR : list Z := str "(null)".

(** musl's printf pieces (Spec/Stdio's convention: the literal before each conversion, then two empty pad pieces,
    then the string) of fprintf(stderr, "%s: %s\n", prog, msg) and of fprintf(stderr, "%s: can't gzopen %s\n", prog,
    name), with prog NULL. *)
Definition pieces_error (msg : list Z) : list (list Z) :=
  [ []; []; []; NULL_STR; str ": "; []; []; msg; [10] ].
Definition pieces_cant_gzopen (name : list Z) : list (list Z) :=
  [ []; []; []; NULL_STR; str ": can't gzopen "; []; []; name; [10] ].

(** The mode the harness builds (the release harness: outmode[2] = d0 % 10 as a raw byte, outmode[3] by d0 % 4):
    "wb", then, when d0 mod 10 is not 0, the byte d0 mod 10 (not a digit character: gzopen skips it and the level
    stays the default) and the strategy letter for d0 mod 4 (none, 'f', 'h', 'R').  outmode is zeroed first and the
    C string ends at its first 0 byte, so when d0 mod 10 is 0 the string is "wb" (byte 3 is not read). *)
Definition mg_outmode (d0 : Z) : list Z :=
  [119; 98] ++
  (if d0 mod 10 =? 0 then []
   else [d0 mod 10] ++ (match d0 mod 4 with 1 => [102] | 2 => [104] | 3 => [82] | _ => [] end)).

(** Equality of byte-value lists (memcmp's 0). *)
Fixpoint zl_eqb (a b : list Z) : bool :=
  match a, b with
  | [], [] => true
  | x :: a', y :: b' => (x =? y) && zl_eqb a' b'
  | _, _ => false
  end.

(** A C string's bytes: the list up to its first 0. *)
Fixpoint cstr (l : list Z) : list Z :=
  match l with
  | [] => []
  | x :: l' => if x =? 0 then [] else x :: cstr l'
  end.

Lemma zl_eqb_eq : forall a b, zl_eqb a b = true <-> a = b.
Proof.
  induction a as [|x a IH]; intros [|y b]; cbn; split; intros H; try discriminate H; try reflexivity.
  - apply andb_prop in H as [H1 H2]. apply Z.eqb_eq in H1. apply IH in H2. subst. reflexivity.
  - injection H as -> ->. rewrite Z.eqb_refl. cbn. apply IH. reflexivity.
Qed.

Section MgH.
Context {CE__ : Ceiling}.
Context {DS IS : Type}.
Variable gops : gz_ops (M GSt) gptr DS IS.
Variable gfuel : nat.
Variable strerror : Z -> list Z.
Local Notation G := (gzst gptr DS IS).

(** error(msg): one fprintf to stderr; "%s" prints the message up to its first NUL ([cstr]); a NULL message prints as
    "(null)". *)
Definition mg_error (msg : option (list Z)) : M GSt unit :=
  stderr_fprintf (pieces_error (match msg with Some s => cstr s | None => NULL_STR end)).

(**    's __wrap_unlink(path): unlink of the sealed name (musl's unlink is unlinkat(AT_FDCWD, path, 0)). *)
Definition mg_unlink (path : list Z) : M GSt Z := g_unlinkatW (sealZ path) 0.

(**    's __wrap_fopen(path, mode): musl's fopen at the sealed name ("w" and "wb" have the same flags). *)
Definition mg_fopen_at (path : list Z) (wr : bool) : M GSt (mfile + Z) := mg_fopen (sealZ path) wr.

(* ------------------------------------------------------------------------- *)
(* gz_compress                                                               *)
(* ------------------------------------------------------------------------- *)

(** A write handle with nothing of the caller's pending: GzContracts' [src_ok] (pending input is in the handle's own
    buffer) and [room_ok], as booleans. *)
Definition wr_handle_ok (f : option G) : bool :=
  match f with
  | Some g =>
      ((s_ain (g_strm g) =? 0) || match s_src (g_strm g) with SrcIn _ => true | _ => false end)
      && ((g_size g =? 0) || (s_ain (g_strm g) =? 0) || (in_off g + s_ain (g_strm g) <=? g_size g))
  | None => true
  end.

(** The fread / gzwrite loop: read up to BUFLEN; stop on 0; a short gzwrite reports gzerror's message and goes on.
    After every gzwrite the handle holds nothing of the caller's pending: a model fact (a live handle has it by its
    invariant; on minigzip's FdFileW out the only failure is gz_init's malloc, before any input is taken:
    07:47Z), asserted here so the walk can call gzwrite again and gzclose after it (GzWriteApiE's [wpre] /
    [wclose_ok] need it); S3 discharges it. *)
Fixpoint mg_compress_loop (fuel : nat) (fin : mfile) (out : option G) : M GSt (mfile * option G) :=
  match fuel with
  | O => munr
  | S fuel' =>
      '(bs, fin') <- mg_fread fin MG_BUFLEN ;;
      if zlen bs =? 0 then mret (fin', out)
      else '(out', r) <- gzwrite gops gfuel out bs (zlen bs) ;;
           massert (wr_handle_ok out') ;;;
           (if r =? zlen bs then mret tt else mg_error (fst (gzerror out'))) ;;;
           mg_compress_loop fuel' fin' out'
  end.

(** The loop after a read of [bs] (the walk's loop head). *)
Definition mg_compress_body (fuel : nat) (fin : mfile) (out : option G) (bs : list Z) : M GSt (mfile * option G) :=
  if zlen bs =? 0 then mret (fin, out)
  else '(out', r) <- gzwrite gops gfuel out bs (zlen bs) ;;
       massert (wr_handle_ok out') ;;;
       (if r =? zlen bs then mret tt else mg_error (fst (gzerror out'))) ;;;
       mg_compress_loop fuel fin out'.

Lemma mg_compress_loop_S : forall fuel fin out,
  mg_compress_loop (S fuel) fin out = '(bs, fin') <- mg_fread fin MG_BUFLEN ;; mg_compress_body fuel fin' out bs.
Proof. reflexivity. Qed.

(** gz_compress(in, out): the loop, fclose(in), gzclose(out) ("failed gzclose" unless Z_OK); returns 0. *)
Definition mg_gz_compress (fuel : nat) (fin : mfile) (out : option G) : M GSt unit :=
  '(fin', out') <- mg_compress_loop fuel fin out ;;
  _ <- mg_fclose fin' ;;
  '(_, rc) <- gzclose gops gfuel out' ;;
  if rc =? Z_OK then mret tt else mg_error (Some (str "failed gzclose")).

(* ------------------------------------------------------------------------- *)
(* gz_uncompress                                                             *)
(* ------------------------------------------------------------------------- *)

(** The gzread / fwrite loop: read up to BUFLENW; a negative result asserts err is Z_ERRNO or Z_MEM_ERROR,
    reports the message and stops; 0 stops; a short fwrite reports and stops.  The bytes a positive gzread returns
    number at most BUFLENW: a model fact (gz_read delivers at most [len]; GzReadContractsG's internal gz_read post
    has it, the API's does not), asserted here so the walk can hand them to fwrite; S3 discharges it with the
    other model facts. *)
Fixpoint mg_uncompress_loop (fuel : nat) (fin : option G) (out : mfile) : M GSt (option G * mfile) :=
  match fuel with
  | O => munr
  | S fuel' =>
      '(fin', len, bs) <- gzread gops gfuel fin MG_BUFLENW ;;
      if len <? 0 then
        let '(msg, err) := gzerror fin' in
        massert (match err with Some e => (e =? Z_ERRNO) || (e =? Z_MEM_ERROR) | None => false end) ;;;
        mg_error msg ;;; mret (fin', out)
      else if len =? 0 then mret (fin', out)
      else massert (zlen bs <=? MG_BUFLENW) ;;;
           '(w, out') <- mg_fwrite out bs ;;
           if w =? len then mg_uncompress_loop fuel' fin' out'
           else mg_error (Some (str "failed fwrite")) ;;; mret (fin', out')
  end.

(** gz_uncompress(in, out): the loop, fclose(out) ("failed fclose" if it fails), gzclose(in) ("failed gzclose"
    unless Z_OK); the two steps after the loop are named for the walk. *)
Definition mg_gzu_end (fin : option G) : M GSt unit :=
  '(_, rc) <- gzclose gops gfuel fin ;;
  if rc =? Z_OK then mret tt else mg_error (Some (str "failed gzclose")).

Definition mg_gzu_tail (fin : option G) (out : mfile) : M GSt unit :=
  r <- mg_fclose out ;;
  (if r =? 0 then mret tt else mg_error (Some (str "failed fclose"))) ;;;
  mg_gzu_end fin.

Definition mg_gz_uncompress (fuel : nat) (fin : option G) (out : mfile) : M GSt unit :=
  '(fin', out') <- mg_uncompress_loop fuel fin out ;; mg_gzu_tail fin' out'.

(* ------------------------------------------------------------------------- *)
(* file_compress / file_uncompress                                           *)
(* ------------------------------------------------------------------------- *)

(** file_compress(IN_NAME, mode): the name check passes (24 + 3 < 1024) and outfile is OUT_NAME; fopen "rb"
    (perror(IN_NAME), -1 on failure); gzopen(OUT_NAME, mode) (the "can't gzopen" line, fclose(in), -1 on
    failure); gz_compress; unlink(IN_NAME); 0. *)
Definition mg_file_compress (fuel : nat) (mode : list Z) : M GSt Z :=
  o <- mg_fopen_at IN_NAME false ;;
  match o with
  | inr e => mg_perror strerror IN_NAME e ;;; mret (-1)
  | inl fin =>
      out <- gzopen gops OUT_NAME mode ;;
      match out with
      | None => stderr_fprintf (pieces_cant_gzopen OUT_NAME) ;;; _ <- mg_fclose fin ;; mret (-1)
      | Some _ => mg_gz_compress fuel fin out ;;; _ <- mg_unlink IN_NAME ;; mret 0
      end
  end.

(** file_uncompress(OUT_NAME): it ends in ".gz", so infile is OUT_NAME and outfile IN_NAME; gzopen "rb" (the
    "can't gzopen" line and -1 on failure); fopen(IN_NAME, "wb") (perror(OUT_NAME) on failure: the argument; then
    gzclose(in), its result ignored, as in C; then -1); gz_uncompress; unlink(OUT_NAME); 0. *)
Definition mg_file_uncompress (fuel : nat) : M GSt Z :=
  fin <- gzopen gops OUT_NAME [114; 98] ;;
  match fin with
  | None => stderr_fprintf (pieces_cant_gzopen OUT_NAME) ;;; mret (-1)
  | Some _ =>
      o <- mg_fopen_at IN_NAME true ;;
      match o with
      | inr e => mg_perror strerror OUT_NAME e ;;; _ <- gzclose gops gfuel fin ;; mret (-1)
      | inl out => mg_gz_uncompress fuel fin out ;;; _ <- mg_unlink OUT_NAME ;; mret 0
      end
  end.

(* ------------------------------------------------------------------------- *)
(* LLVMFuzzerTestOneInput                                                    *)
(* ------------------------------------------------------------------------- *)

(** The read-back loop: read up to BUFLEN at [off]; stop on 0; each chunk must lie inside [d] and equal it. *)
Fixpoint mg_check_loop (fuel : nat) (d : list Z) (f : mfile) (off : Z) : M GSt mfile :=
  match fuel with
  | O => munr
  | S fuel' =>
      '(bs, f') <- mg_fread f MG_BUFLEN ;;
      if zlen bs =? 0 then mret f'
      else massert ((off + zlen bs <=? zlen d)
                    && zl_eqb bs (firstn (List.length bs) (skipn (Z.to_nat off) d))) ;;;
           mg_check_loop fuel' d f' (off + zlen bs)
  end.

(** One LLVMFuzzerTestOneInput(d): 0 for every input the harness accepts.  The read-back runs only when
    file_compress and then file_uncompress both returned 0; either one's nonzero result returns 0 at once. *)
Definition mg_fuzz_one (d : list Z) : M GSt Z :=
  if (zlen d <? 1) || (MG_MAXSIZE <? zlen d) then mret 0 else
  let fuel := S (S (Z.to_nat (zlen d))) in
  o <- mg_fopen_at IN_NAME true ;;
  match o with
  | inr e => mg_perror strerror IN_NAME e ;;; mret 0
  | inl f =>
      '(w, f') <- mg_fwrite f d ;;
      (if w =? zlen d then mret tt else mg_error (Some (str "failed fwrite"))) ;;;
      r <- mg_fclose f' ;;
      (if r =? 0 then mret tt else mg_error (Some (str "failed fclose"))) ;;;
      let mode := mg_outmode (hd 0 d) in
      rc <- mg_file_compress fuel mode ;;
      (if rc =? 0 then
        (ru <- mg_file_uncompress fuel ;;
         (if ru =? 0 then
            (o2 <- mg_fopen_at IN_NAME false ;;
             match o2 with
             | inr e => mg_perror strerror IN_NAME e ;;; mret 0
             | inl g =>
                 g' <- mg_check_loop fuel d g 0 ;;
                 r2 <- mg_fclose g' ;;
                 (if r2 =? 0 then mret tt else mg_error (Some (str "failed fclose"))) ;;;
                 mret 0
             end)
          else mret 0))
      else mret 0)
  end.

End MgH.
