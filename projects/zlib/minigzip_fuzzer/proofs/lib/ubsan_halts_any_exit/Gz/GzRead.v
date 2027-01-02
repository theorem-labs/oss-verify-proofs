(** * Gz.GzRead — the reference model of zlib's gzread.c

    [gz_load], [gz_avail], [gz_look], [gz_decomp], [gz_fetch], [gz_skip], [gz_read], and the API:
    [gzread], [gzfread], [gzgetc] / [gzgetc_], [gzungetc], [gzgets], [gzdirect], [gzclose_r].

    Reading keeps [in] at [size] bytes and [out] at [2 * size]; [next_in] always points into [in].
    The bytes a read delivers to the caller's buffer are returned with the C result.  When [gz_read]
    loads or inflates straight into the caller's buffer, [next_out] / [x.next] point there in C; the
    model returns those bytes and leaves [x.next] alone ([gz_read] sets [x.have] to 0 at once, and
    [x.next] is reassigned before it is read again).  Loops run on the section's fuel [gfuel]. *)

From Stdlib Require Import ZArith List Bool.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps.
Import ListNotations.
Local Open Scope Z_scope.

Section Read.
Context {M : Type -> Type} {ptr DS IS : Type}.
Variable ops : gz_ops M ptr DS IS.
Variable gfuel : nat.
Local Notation G := (gzst ptr DS IS).
Local Notation ret := (gret ops).
Local Notation unr := (gunr ops).
Local Notation "x <- m ;; k" := (gbind ops m (fun x => k))
  (at level 61, m at next level, right associativity).
Local Notation "' p <- m ;; k" := (gbind ops m (fun x => match x with p => k end))
  (at level 61, p pattern, m at next level, right associativity).
Local Notation "m ;;; k" := (gbind ops m (fun _ => k)) (at level 61, right associativity).

(** 1.4 (gzread.c 1.4, every reading API entry): [mode != GZ_READ], or a serious error that is not a stall
    with nothing buffered ([err] not Z_OK / Z_BUF_ERROR, [!again], [x.have == 0]); data read before an error is
    delivered until it is exhausted.  Past the check, a stall is cleared ([read_unstall]: gz_error(Z_OK)). *)
Definition read_blocked (g : G) : bool :=
  negb ((g_err g =? Z_OK) || (g_err g =? Z_BUF_ERROR)) && (g_again g =? 0) && (x_have (g_x g) =? 0).
Definition not_reading (g : G) : bool := negb (g_mode g =? GZ_READ) || read_blocked g.
Definition read_unstall (g : G) : M G := if negb (g_again g =? 0) then gz_error ops g Z_OK None else ret g.

(* ------------------------------------------------------------------------- *)
(* gz_load, gz_avail                                                         *)
(* ------------------------------------------------------------------------- *)

(** [do { ... } while ( *have < len)]: read until [len] bytes, end of file (0) or an error.  1.4: a read that
    answers EAGAIN (BLOCKED) sets [again] and is a success if some bytes were read (gz_load returns 0), else
    the usual Z_ERRNO. *)
Fixpoint gz_load_loop (n : nat) (g : G) (len : Z) (acc : list Z) : M (G * list Z * Z)%type :=
  match n with
  | O => unr
  | S n' =>
      let get := Z.min (len - zlen acc) GZ_MAXPUT in
      r <- c_read ops (g_fd g) get ;;
      match r with
      | inr e =>
          let ga := if blocked e then set_again 1 g else g in
          if blocked e && negb (zlen acc =? 0) then ret (ga, acc, 0)
          else g' <- gz_error ops ga Z_ERRNO (Some (gstrerror ops e)) ;; ret (g', acc, -1)
      | inl (0, _) => ret (set_eof 1 g, acc, 0)
      | inl (k, bs) =>
          let acc' := acc ++ firstn (Z.to_nat k) bs in
          if zlen acc' <? len then gz_load_loop n' g len acc' else ret (g, acc', 0)
      end
  end.

(** gz_load(state, buf, len, &have): the bytes read (C: [have] of them at [buf]), and -1 or 0.  1.4 first
    clears [again] (and errno). *)
Definition gz_load (g : G) (len : Z) : M (G * list Z * Z)%type := gz_load_loop gfuel (set_again 0 g) len [].

(** gz_avail: move the pending input to the start of [in], fill the rest from the file.  (1.4 skips the copy
    when next_in == in; the model's copy is then the identity on [in].) *)
Definition gz_avail (g : G) : M (G * Z)%type :=
  if negb ((g_err g =? Z_OK) || (g_err g =? Z_BUF_ERROR)) then ret (g, -1)
  else if negb (g_eof g =? 0) then ret (g, 0)
  else
    let ain := s_ain (g_strm g) in
    let g1 := if negb (ain =? 0) then set_inb (lput (b_data (g_in g)) 0 (in_avail g)) g else g in
    '(g2, got, r) <- gz_load g1 (g_size g1 - ain) ;;
    (* the bytes read before a failing read are in [in] (at avail_in) even then, though avail_in is not
       updated *)
    if r =? -1 then ret (set_inb (lput (b_data (g_in g2)) ain got) g2, -1)
    else ret (set_src (SrcIn 0) (set_ain (ain + zlen got) (set_inb (lput (b_data (g_in g2)) ain got) g2)), 0).

(* ------------------------------------------------------------------------- *)
(* gz_look                                                                   *)
(* ------------------------------------------------------------------------- *)

(** Look for a gzip header (gzread.c 1.4 l.96-177): allocate on first use; then, with transparent reading off
    (mode 'G', direct = -1) or after a first member (junk = 0), go to GZIP at once; else load and test the first
    FOUR bytes (O1: 31 139 8 <32) for GZIP, or copy (COPY).  Trailing garbage is now gz_decomp's (O6).  0, or
    -1. *)
Definition gz_look (g : G) : M (G * Z)%type :=
  '(g1, r1) <-
    (if g_size g =? 0 then
       pi <- gmalloc ops (g_want g) ;;
       po <- gmalloc ops (g_want g * 2) ;;
       match pi, po with
       | Some i, Some o =>
           inb <- gfresh ops i (g_want g) ;;
           outb <- gfresh ops o (g_want g * 2) ;;
           let ga := set_size (g_want g) (set_out (mkBuf (Some o) outb) (set_in (mkBuf (Some i) inb) g)) in
           (* avail_in = 0; next_in = NULL *)
           let gb := set_src (SrcIn 0) (set_ain 0 ga) in
           ri <- gi_init2 ops ;;
           match ri with
           | inl is => ret (set_z (ZInf is) gb, 0)
           | inr _ =>
               gfree ops (Some o) ;;; gfree ops (Some i) ;;;
               g' <- gz_error ops (set_size 0 gb) Z_MEM_ERROR (Some msg_out_of_memory) ;; ret (g', -1)
           end
       | _, _ =>
           gfree ops po ;;; gfree ops pi ;;;
           g' <- gz_error ops g Z_MEM_ERROR (Some msg_out_of_memory) ;; ret (g', -1)
       end
     else ret (g, 0)) ;;
  if r1 =? -1 then ret (g1, -1)
  else if (g_direct g1 =? -1) || (g_junk g1 =? 0) then
    (* 1.4: transparent reading disabled (mode 'G'), or a member after the first: go to gzip at once, after
       waiting for input before committing to a later member *)
    '(g2, r2, stop) <-
      (if (g_junk g1 =? 0) && (s_ain (g_strm g1) =? 0) then
         '(ga, ra) <- gz_avail g1 ;;
         if ra =? -1 then ret (ga, -1, true)
         else if s_ain (g_strm ga) =? 0 then ret (ga, 0, true)
         else ret (ga, 0, false)
       else ret (g1, 0, false)) ;;
    if stop then ret (g2, r2)
    else
      match s_z (g_strm g2) with
      | ZInf is =>
          (* junk = junk != -1: a later member is a junk candidate until it decompresses *)
          ret (set_direct 0 (set_junk (if g_junk g2 =? -1 then 0 else 1)
                               (set_how GZIP (set_z (ZInf (gi_reset ops is)) g2))), 0)
      | _ => unr
      end
  else
    (* at the start with auto-detect: load the header bytes (an empty input is a transparent read of none) *)
    '(g2, r2) <- gz_avail g1 ;;
    if r2 =? -1 then ret (g2, -1)
    else if (s_ain (g_strm g2) =? 0) || (negb (g_again g2 =? 0) && (s_ain (g_strm g2) <? 4)) then ret (g2, 0)
    else
      let ib := in_avail g2 in
      (* O1: gzip only if the first four bytes are 31 139 8 (<32) *)
      if (s_ain (g_strm g2) >? 3) && (lget ib 0 =? 31) && (lget ib 1 =? 139) && (lget ib 2 =? 8)
         && (lget ib 3 <? 32) then
        match s_z (g_strm g2) with
        | ZInf is => ret (set_direct 0 (set_junk 0 (set_how GZIP (set_z (ZInf (gi_reset ops is)) g2))), 0)
        | _ => unr
        end
      else
        (* raw i/o: copy the leftover input to [out] (1.4 leaves direct as gz_open set it) *)
        let g3 := set_have (s_ain (g_strm g2))
                    (set_outb (lput (b_data (g_out g2)) 0 ib) (set_xnext 0 g2)) in
        ret (set_how COPY (set_ain 0 g3), 0).

(* ------------------------------------------------------------------------- *)
(* gz_decomp, gz_fetch, gz_skip                                              *)
(* ------------------------------------------------------------------------- *)

(** The inflate loop of gz_decomp (gzread.c 1.4 l.187-232), to [out] at [next_out] ([user = false]) or to the
    caller's buffer ([user = true]; the bytes are collected in [acc]).  The result code is C's [ret] at the loop's
    exit: inflate's last answer, [state->err] after a failed gz_avail, or Z_OK after trailing garbage.  1.4: any
    output clears [junk]; every failure BREAKS (so [x.have] / [x.next] still describe what was produced: O5);
    at end of input only a non-stall raises "unexpected end of file"; a Z_DATA_ERROR while [junk == 1] (a later
    member that has produced nothing) is trailing garbage: [avail_in = 0], [eof], [how = LOOK], Z_OK (O6).
    [had] is avail_out at gz_decomp's entry; [rprev] the previous answer (Z_OK at first). *)
Fixpoint gz_decomp_loop (n : nat) (g : G) (user : bool) (acc : list Z) (had rprev : Z)
    : M (G * list Z * Z)%type :=
  match n with
  | O => unr
  | S n' =>
      '(g1, r1) <- (if s_ain (g_strm g) =? 0 then gz_avail g else ret (g, 0)) ;;
      if r1 =? -1 then ret (g1, acc, g_err g1)
      else if s_ain (g_strm g1) =? 0 then
        g' <- (if g_again g1 =? 0 then gz_error ops g1 Z_BUF_ERROR (Some msg_unexpected_eof) else ret g1) ;;
        ret (g', acc, rprev)
      else
        match s_z (g_strm g1) with
        | ZInf is =>
            '(is', used, outb, rc, zmsg) <- gi_inflate ops is (in_avail g1) (s_aout (g_strm g1)) ;;
            let g2 := in_advance used (set_z (ZInf is') g1) in
            let '(g3, acc') :=
              if user then (set_aout (s_aout (g_strm g2) - zlen outb) g2, acc ++ outb)
              else (out_put outb g2, acc) in
            (* any decompressed data marks this as a real gzip stream *)
            let g4 := if s_aout (g_strm g3) <? had then set_junk 0 g3 else g3 in
            if (rc =? Z_STREAM_ERROR) || (rc =? Z_NEED_DICT) then
              g' <- gz_error ops g4 Z_STREAM_ERROR (Some msg_inflate_corrupt) ;; ret (g', acc', rc)
            else if rc =? Z_MEM_ERROR then
              g' <- gz_error ops g4 Z_MEM_ERROR (Some msg_out_of_memory) ;; ret (g', acc', rc)
            else if rc =? Z_DATA_ERROR then
              if g_junk g4 =? 1 then ret (set_how LOOK (set_eof 1 (set_ain 0 g4)), acc', Z_OK)
              else
                g' <- gz_error ops g4 Z_DATA_ERROR (Some (match zmsg with Some m => m | None => msg_data_error end)) ;;
                ret (g', acc', rc)
            else if negb (s_aout (g_strm g4) =? 0) && negb (rc =? Z_STREAM_END) then
              gz_decomp_loop n' g4 user acc' had rc
            else ret (g4, acc', rc)
        | _ => unr   (* decompressing past gz_look: the stream holds its inflate state *)
        end
  end.

(** gz_decomp: decompress into [avail_out] / [next_out]; [x.have] / [x.next] describe what was produced (for
    [out]), also after a failure (1.4); a completed stream clears [junk] and sends [how] back to LOOK.  The
    bytes produced (for the caller's buffer), and 0 or -1 ([ret != Z_OK]). *)
Definition gz_decomp (g : G) (user : bool) : M (G * list Z * Z)%type :=
  let had := s_aout (g_strm g) in
  '(g1, acc, rc) <- gz_decomp_loop gfuel g user [] had Z_OK ;;
  let have := had - s_aout (g_strm g1) in
  let g2 := set_have have g1 in
  let g3 := if user then g2 else set_xnext (s_nout (g_strm g2) - have) g2 in
  if rc =? Z_STREAM_END then ret (set_how LOOK (set_junk 0 g3), acc, 0)
  else ret (g3, acc, if rc =? Z_OK then 0 else -1).

(** gz_fetch: refill [out] by looking, copying or decompressing, until there is output or the input
    is exhausted.  0, or -1. *)
Fixpoint gz_fetch_loop (n : nat) (g : G) : M (G * Z)%type :=
  match n with
  | O => unr
  | S n' =>
      '(g1, r1, done) <-
        (if g_how g =? LOOK then
           '(ga, ra) <- gz_look g ;;
           if ra =? -1 then ret (ga, -1, true)
           else if g_how ga =? LOOK then ret (ga, 0, true)
           else ret (ga, 0, false)
         else if g_how g =? COPY then
           '(ga, got, ra) <- gz_load g (g_size g * 2) ;;
           (* gz_load counts into &state->x.have.  1.4's gz_error no longer zeroes it, so after a failed read
              x.have is the bytes read before it, and x.next is NOT reset to out (C returns -1 before that
              store): the model keeps both as C leaves them *)
           (*        2026-11-12 (lead's ruling on S6's ASK F1, option (c)): a read that fails AFTER bytes came in
              leaves x.have = the bytes read with x.next stale, a state the gz relation does not describe; it is
              not reached (a case the instance shows impossible: at the instance a read on the read fd never
              fails, Mg3/MgRFile.c_read_rst_any), so the model marks that corner [unr].  A read that fails with no
              byte read is as before *)
           if ra =? -1 then
             (if zlen got =? 0
              then ret (set_have (zlen got) (set_outb (lput (b_data (g_out ga)) 0 got) ga), -1, true)
              else unr)
           else ret (set_xnext 0 (set_have (zlen got) (set_outb (lput (b_data (g_out ga)) 0 got) ga)), 0, true)
         else if g_how g =? GZIP then
           let ga := set_nout 0 (set_aout (g_size g * 2) g) in
           '(gb, _, rb) <- gz_decomp ga false ;;
           if rb =? -1 then ret (gb, -1, true) else ret (gb, 0, false)
         else
           (* 1.4: an unknown [how] *)
           g' <- gz_error ops g Z_STREAM_ERROR (Some msg_state_corrupt) ;; ret (g', -1, true)) ;;
      if done then ret (g1, r1)
      else if (x_have (g_x g1) =? 0) && ((g_eof g1 =? 0) || negb (s_ain (g_strm g1) =? 0))
      then gz_fetch_loop n' g1
      else ret (g1, 0)
  end.

(** 1.4 (gzread.c 1.4 l.255-289): after a serious error (unless a stall) only what is already in [out] is
    delivered: gz_fetch returns -1 at once. *)
Definition gz_fetch (g : G) : M (G * Z)%type :=
  if negb ((g_err g =? Z_OK) || (g_err g =? Z_BUF_ERROR)) && (g_again g =? 0) then ret (g, -1)
  else gz_fetch_loop gfuel g.

(** 1.4's gz_skip_have: apply as much of the pending skip as [x.have] allows (GT_OFF is false). *)
Definition gz_skip_have (g : G) : G :=
  let k := if x_have (g_x g) >? g_skip g then g_skip g else x_have (g_x g) in
  set_skip14 (g_skip g - k)
    (set_pos (x_pos (g_x g) + k) (set_xnext (x_next (g_x g) + k) (set_have (x_have (g_x g) - k) g))).

(** gz_skip (gzread.c 1.4 l.295-333): skip [state->skip] (> 0) uncompressed bytes, or to the end of the file.
    1.4: at the end of input inside a gzip member with no error yet, "unexpected end of file" (Z_BUF_ERROR);
    then skip = 0 and past = 1; a failed fetch that still produced output is consumed first. *)
Fixpoint gz_skip_loop (n : nat) (g : G) : M (G * Z)%type :=
  match n with
  | O => unr
  | S n' =>
      '(g1, r, stop) <-
        (if negb (x_have (g_x g) =? 0) then ret (gz_skip_have g, 0, false)
         else if negb (g_eof g =? 0) && (s_ain (g_strm g) =? 0) then
           g' <- (if (g_how g =? GZIP) && (g_err g =? Z_OK)
                  then gz_error ops g Z_BUF_ERROR (Some msg_unexpected_eof) else ret g) ;;
           ret (set_past 1 (set_skip14 0 g'), 0, true)
         else
           '(ga, ra) <- gz_fetch g ;;
           if (ra =? -1) && (x_have (g_x ga) =? 0) then ret (ga, -1, true) else ret (ga, 0, false)) ;;
      if stop then ret (g1, r)
      else if g_skip g1 =? 0 then ret (g1, 0)
      else gz_skip_loop n' g1
  end.

Definition gz_skip (g : G) : M (G * Z)%type := gz_skip_loop gfuel g.

(** 1.4: [if (state->skip && gz_skip(state) == -1) ...] (the ghost seek is (skip != 0)). *)
Definition gz_skip_pending (g : G) : M (G * Z)%type :=
  if negb (g_skip g =? 0) then gz_skip g else ret (g, 0).

(* ------------------------------------------------------------------------- *)
(* gz_read                                                                   *)
(* ------------------------------------------------------------------------- *)

(** The [do { ... } while (len && !err)] loop of gz_read (gzread.c 1.4 l.354-413): the bytes delivered so far
    in [acc], and the length still wanted.  1.4 (O5): a failure no longer discards what was read: a copy from
    [out] stops the loop after it if [state->err] is set (a deferred error); a failed fetch stops it only when
    it left no output; a direct load or decompress keeps the bytes it produced and stops; at the end of input
    inside a gzip member with no error yet, "unexpected end of file" (Z_BUF_ERROR). *)
Fixpoint gz_read_loop (n : nat) (g : G) (len : Z) (acc : list Z) : M (G * list Z * Z)%type :=
  match n with
  | O => unr
  | S n' =>
      let k := Z.min len UINT_MAX in
      if negb (x_have (g_x g) =? 0) then
        (* copy from the output buffer *)
        let k := Z.min k (x_have (g_x g)) in
        let bs := lsub (b_data (g_out g)) (x_next (g_x g)) k in
        let g1 := set_pos (x_pos (g_x g) + k)
                    (set_have (x_have (g_x g) - k) (set_xnext (x_next (g_x g) + k) g)) in
        if (len - k =? 0) || negb (g_err g1 =? Z_OK) then ret (g1, acc ++ bs, len - k)
        else gz_read_loop n' g1 (len - k) (acc ++ bs)
      else if negb (g_eof g =? 0) && (s_ain (g_strm g) =? 0) then
        g' <- (if (g_how g =? GZIP) && (g_err g =? Z_OK)
               then gz_error ops g Z_BUF_ERROR (Some msg_unexpected_eof) else ret g) ;;
        ret (g', acc, len)
      else if (g_how g =? LOOK) || (k <? g_size g * 2) then
        (* small len or new stream: load up the output buffer, then go back to the copy *)
        '(g1, r1) <- gz_fetch g ;;
        if (r1 =? -1) && (x_have (g_x g1) =? 0) then ret (g1, acc, len) else gz_read_loop n' g1 len acc
      else if g_how g =? COPY then
        (* large len: read directly into the caller's buffer (the bytes read count even on a failure) *)
        '(g1, got, r1) <- gz_load g k ;;
        let g2 := set_pos (x_pos (g_x g1) + zlen got) g1 in
        if (len - zlen got =? 0) || (r1 =? -1) then ret (g2, acc ++ got, len - zlen got)
        else gz_read_loop n' g2 (len - zlen got) (acc ++ got)
      else
        (* large len, GZIP: decompress directly into the caller's buffer (likewise) *)
        '(g1, got, r1) <- gz_decomp (set_aout k g) true ;;
        let k' := x_have (g_x g1) in
        let g2 := set_pos (x_pos (g_x g1) + k') (set_have 0 g1) in
        if (len - k' =? 0) || (r1 =? -1) then ret (g2, acc ++ got, len - k')
        else gz_read_loop n' g2 (len - k') (acc ++ got)
  end.

(** gz_read(state, buf, len): the bytes read into [buf] (C returns their number), also before an error (1.4:
    the error is deferred to the next call).  [past] is set when bytes were still wanted at end of file. *)
Definition gz_read (g : G) (len : Z) : M (G * list Z)%type :=
  if len =? 0 then ret (g, [])
  else
    '(g1, r1) <- gz_skip_pending g ;;
    if r1 =? -1 then ret (g1, [])
    else
      '(g2, got, lft) <- gz_read_loop gfuel g1 len [] ;;
      ret (if negb (lft =? 0) && negb (g_eof g2 =? 0) then set_past 1 g2 else g2, got).

(* ------------------------------------------------------------------------- *)
(* The API                                                                   *)
(* ------------------------------------------------------------------------- *)

(** gzread(file, buf, len), [len] unsigned: the C result and the bytes read into [buf]. *)
Definition gzread (f : option G) (len : Z) : M (option G * Z * list Z)%type :=
  match f with
  | None => ret (None, -1, [])
  | Some g0 =>
      if not_reading g0 then ret (Some g0, -1, [])
      else
        g <- read_unstall g0 ;;
        if len >? INT_MAX then   (* (int)len < 0: keep a pending serious error *)
          g' <- (if (g_err g =? Z_OK) || (g_err g =? Z_BUF_ERROR)
                 then gz_error ops g Z_STREAM_ERROR (Some msg_req_not_int) else ret g) ;;
          ret (Some g', -1, [])
        else
          '(g1, got) <- gz_read g len ;;
          let k := zlen got in
          if (k =? 0) && negb ((g_err g1 =? Z_OK) || (g_err g1 =? Z_BUF_ERROR)) then ret (Some g1, -1, got)
          else if (k =? 0) && negb (g_again g1 =? 0) then
            (* a stall after some input but no output: not EOF *)
            g' <- gz_error ops g1 Z_ERRNO (Some (gstrerror ops EAGAIN)) ;; ret (Some g', -1, got)
          else ret (Some g1, k, got)
  end.

(** gzfread(buf, size, nitems, file): the number of whole items read, and the bytes. *)
Definition gzfread (size nitems : Z) (f : option G) : M (option G * Z * list Z)%type :=
  match f with
  | None => ret (None, 0, [])
  | Some g0 =>
      if not_reading g0 then ret (Some g0, 0, [])
      else
        g <- read_unstall g0 ;;
        let len := (nitems * size) mod 2 ^ 64 in
        if negb (size =? 0) && negb (len / size =? nitems) then
          g' <- (if (g_err g =? Z_OK) || (g_err g =? Z_BUF_ERROR)
                 then gz_error ops g Z_STREAM_ERROR (Some msg_req_not_size_t) else ret g) ;;
          ret (Some g', 0, [])
        else if len =? 0 then ret (Some g, 0, [])
        else '(g1, got) <- gz_read g len ;; ret (Some g1, zlen got / size, got)
  end.

(** gzgetc(file) (and gzgetc_, the same function). *)
Definition gzgetc (f : option G) : M (option G * Z)%type :=
  match f with
  | None => ret (None, -1)
  | Some g0 =>
      if not_reading g0 then ret (Some g0, -1)
      else
      g <- read_unstall g0 ;;
      if negb (x_have (g_x g) =? 0) then
        let c := lget (b_data (g_out g)) (x_next (g_x g)) in
        ret (Some (set_xnext (x_next (g_x g) + 1) (set_pos (x_pos (g_x g) + 1) (set_have (x_have (g_x g) - 1) g))), c)
      else
        '(g1, got) <- gz_read g 1 ;;
        ret (Some g1, match got with c :: _ => c | [] => -1 end)
  end.

Definition gzgetc_ := gzgetc.

(** gzungetc(c, file). *)
Definition gzungetc (c : Z) (f : option G) : M (option G * Z)%type :=
  match f with
  | None => ret (None, -1)
  | Some g =>
      if negb (g_mode g =? GZ_READ) then ret (Some g, -1)
      else
      (* in case this was just opened, set up the input buffer *)
      gl <- (if (g_how g =? LOOK) && (x_have (g_x g) =? 0)
             then '(g', _) <- gz_look g ;; ret g' else ret g) ;;
      (* 1.4: after a serious error a byte can still be pushed back, if there is an output buffer *)
      if negb ((g_err gl =? Z_OK) || (g_err gl =? Z_BUF_ERROR)) && (g_again gl =? 0) && (g_size gl =? 0)
      then ret (Some gl, -1)
      else
        g0 <- read_unstall gl ;;
        '(g1, r1) <- gz_skip_pending g0 ;;
        if r1 =? -1 then ret (Some g1, -1)
        else if c <? 0 then ret (Some g1, -1)
        else
          let cap := g_size g1 * 2 in
          let b := Z.land c 255 in
          if x_have (g_x g1) =? 0 then
            (* empty: put the byte at the end of [out] *)
            let g2 := set_past 0 (set_pos (x_pos (g_x g1) - 1)
                        (set_outb (lset1 (b_data (g_out g1)) (cap - 1) b) (set_xnext (cap - 1) (set_have 1 g1)))) in
            ret (Some g2, c)
          else if x_have (g_x g1) =? cap then
            (* 1.4: keep a pending serious error *)
            g' <- (if (g_err g1 =? Z_OK) || (g_err g1 =? Z_BUF_ERROR)
                   then gz_error ops g1 Z_DATA_ERROR (Some msg_no_room) else ret g1) ;;
            ret (Some g', -1)
          else
            (* slide the data to the end of [out] if it starts at [out] *)
            let have := x_have (g_x g1) in
            let g2 := if x_next (g_x g1) =? 0 then
                        let ob := b_data (g_out g1) in
                        set_xnext (cap - have) (set_outb (lput ob (cap - have) (lsub ob 0 have)) g1)
                      else g1 in
            let nx := x_next (g_x g2) - 1 in
            let g3 := set_past 0 (set_pos (x_pos (g_x g2) - 1)
                        (set_outb (lset1 (b_data (g_out g2)) nx b) (set_xnext nx (set_have (have + 1) g2)))) in
            ret (Some g3, c)
  end.

(** The copy loop of gzgets: up to a newline or [left] bytes.  1.4: a failed fetch that left no output ends
    the loop with what was copied (the flag), no longer NULL. *)
Fixpoint gzgets_loop (n : nat) (g : G) (left : Z) (acc : list Z) : M (G * list Z * bool)%type :=
  match n with
  | O => unr
  | S n' =>
      '(g1, r1) <- (if x_have (g_x g) =? 0 then gz_fetch g else ret (g, 0)) ;;
      if (r1 =? -1) && (x_have (g_x g1) =? 0) then ret (g1, acc, true)
      else if x_have (g_x g1) =? 0 then ret (set_past 1 g1, acc, false)   (* end of file *)
      else
        let k := Z.min (x_have (g_x g1)) left in
        let window := lsub (b_data (g_out g1)) (x_next (g_x g1)) k in
        (* memchr for '\n' *)
        let '(k', eol) :=
          match find (fun p => snd p =? 10) (combine (seq 0 (length window)) window) with
          | Some (i, _) => (Z.of_nat i + 1, true)
          | None => (k, false)
          end in
        let bs := firstn (Z.to_nat k') window in
        let g2 := set_pos (x_pos (g_x g1) + k')
                    (set_xnext (x_next (g_x g1) + k') (set_have (x_have (g_x g1) - k') g1)) in
        if negb (left - k' =? 0) && negb eol then gzgets_loop n' g2 (left - k') (acc ++ bs)
        else ret (g2, acc ++ bs, false)
  end.

(** gzgets(file, buf, len) (gzread.c 1.4 l.613-681): the string read ([None] = NULL), without its terminating
    NUL.  1.4: an error after some bytes returns them; NULL only when nothing was read and [len > 1], so
    [len = 1] returns the empty string (1.3.1: NULL). *)
Definition gzgets (f : option G) (len : Z) : M (option G * option (list Z))%type :=
  match f with
  | None => ret (None, None)
  | Some g0 =>
      if len <? 1 then ret (Some g0, None)
      else if not_reading g0 then ret (Some g0, None)
      else
        g <- read_unstall g0 ;;
        '(g1, r1) <- gz_skip_pending g ;;
        if r1 =? -1 then ret (Some g1, None)
        else if len - 1 =? 0 then ret (Some g1, Some [])   (* left = 0: nothing copied, the empty string *)
        else
          '(g2, got, _) <- gzgets_loop gfuel g1 (len - 1) [] ;;
          ret (Some g2, match got with [] => None | _ => Some got end)
  end.

(** gzdirect(file) (gzread.c 1.4 l.683-701): right after an open, look, and apply a pending skip to what that
    buffered ([gz_skip_have]); 1 iff transparent ([direct == 1]; mode 'G' has direct = -1). *)
Definition gzdirect (f : option G) : M (option G * Z)%type :=
  match f with
  | None => ret (None, 0)
  | Some g =>
      g0 <- (if (g_mode g =? GZ_READ) && (g_how g =? LOOK) && (x_have (g_x g) =? 0)
             then '(g', _) <- gz_look g ;; ret (gz_skip_have g') else ret g) ;;
      ret (Some g0, if g_direct g0 =? 1 then 1 else 0)
  end.

(** gzclose_r(file): free everything, close the file; Z_ERRNO if close failed, else Z_BUF_ERROR if
    that was the last error, else Z_OK. *)
Definition gzclose_r (f : option G) : M (option G * Z)%type :=
  match f with
  | None => ret (None, Z_STREAM_ERROR)
  | Some g =>
      if negb (g_mode g =? GZ_READ) then ret (Some g, Z_STREAM_ERROR)
      else
        (if negb (g_size g =? 0) then
           (match s_z (g_strm g) with
            | ZInf is => _ <- gi_end ops is ;; ret tt
            | _ => unr
            end) ;;;
           gfree ops (b_ptr (g_out g)) ;;; gfree ops (b_ptr (g_in g))
         else ret tt) ;;;
        let err := if g_err g =? Z_BUF_ERROR then Z_BUF_ERROR else Z_OK in
        g1 <- gz_error ops g Z_OK None ;;
        gfree ops (Some (fst (g_path g1))) ;;;
        rc <- c_close ops (g_fd g1) ;;
        gfree ops (Some (g_self g1)) ;;;
        ret (None, match rc with inr _ => Z_ERRNO | inl _ => err end)
  end.

End Read.
