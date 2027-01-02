(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * Gz.GzWrite — the reference model of zlib's gzwrite.c

    [gz_init], [gz_comp], [gz_zero], [gz_write], and the API: [gzwrite], [gzfwrite], [gzputc],
    [gzputs], [gzvprintf] / [gzprintf], [gzflush], [gzsetparams], [gzclose_w].  Each definition follows
    its C function statement by statement; the comments quote the C where the model's shape differs.

    The API functions take and return the file as [option gzst] (NULL = [None]) with the C return value;
    [gzclose_w] returns [None] (the state is freed).  Loops run on the section's fuel [gfuel]: running
    out is [gunr] (the instance shows the fuel suffices, as [Spec.ZTarget.iloop] does).

    zlib 1.4 (              ,           ; gzwrite.c 1.4): the API's entry check tolerates a stall
    ([err != Z_OK && !again]) and clears the error ([gz_error(state, Z_OK, NULL)]); writes clear and set
    [again]; [gz_comp] starts a new member on a flush after a completed one (O2); [gz_zero] works off
    [state->skip], counting only consumed zeros; [gz_write] counts only consumed bytes and points [next_in]
    back at [in]; [gzvprintf] vacates [in]'s second half ([gz_vacate]).  [again] is 0 on regular files (no
    EAGAIN), so every stall arm is dead there; the model keeps them, as the C does.

    1.3.1's stale caller's buffer (      after a failed [gz_comp] in [gz_write]'s direct branch, [next_in]
    still pointed into the caller's buffer with [avail_in > 0]) cannot arise at 1.4, which resets
    [avail_in = 0; next_in = in] on that failure.  [in_short] / [src_stale] / [in_read] stay for the
    consumers that name them; [in_short] is false on every 1.4 state. *)

From Stdlib Require Import ZArith List Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Gz.GzDefs Core.Gz.GzOps.
Import ListNotations.
Local Open Scope Z_scope.

Section Write.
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

(** 1.4: [state->mode != GZ_WRITE || (state->err != Z_OK && !state->again)] (no serious error); every API entry
    that passes it then calls [gz_error(state, Z_OK, NULL)]. *)
Definition not_writing (g : G) : bool :=
  negb (g_mode g =? GZ_WRITE) || (negb (g_err g =? Z_OK) && (g_again g =? 0)).

(* ------------------------------------------------------------------------- *)
(* A stale caller's buffer (    )                                            *)
(* ------------------------------------------------------------------------- *)

(** [next_in] into a caller's buffer whose bytes the model no longer holds: a [SrcUser] list too short for a nonzero
    [avail_in].  Only gz_write's failure arm makes one ([src_stale]); every other handle's list holds its pending bytes
    (GzStale.gz_mem_long). *)
Definition in_short (g : G) : bool :=
  match s_src (g_strm g) with
  | SrcUser bs off => negb (s_ain (g_strm g) =? 0) && (zlen bs <? off + s_ain (g_strm g))
  | SrcIn _ => false
  end.

(** gz_write's failure arm: the caller's buffer is forgotten; its offset and [avail_in] stay. *)
Definition src_stale (g : G) : G :=
  match s_src (g_strm g) with
  | SrcUser _ off => set_src (SrcUser [] off) g
  | SrcIn _ => g
  end.

(** A read of the [avail_in] bytes at [next_in] (deflate's input, direct mode's write buffer): the model's bytes, or,
    from a stale buffer, a pick of exactly [avail_in] bytes, which are the machine's bytes at that read ([gfresh]'s
    answer: no instance reads the handle it is given). The source stays short, so each later read picks again. *)
Definition in_read {A : Type} (g : G) (k : list Z -> M A) : M A :=
  if in_short g then (bs <- gfresh ops (g_self g) (s_ain (g_strm g)) ;; k bs) else k (in_avail g).

(** The rewrite that removes the pick wherever the list holds the bytes. *)
Lemma in_read_long : forall (A : Type) (g : G) (k : list Z -> M A), in_short g = false -> in_read g k = k (in_avail g).
Proof. intros A g k H. unfold in_read. rewrite H. reflexivity. Qed.

(* ------------------------------------------------------------------------- *)
(* gz_init                                                                   *)
(* ------------------------------------------------------------------------- *)

(** Allocate [in] (double size, for gzprintf), and unless direct, [out] and the deflate state
    (gzip wrapper).  0, or -1 with Z_MEM_ERROR ("out of memory", whatever deflateInit2 returned). *)
Definition gz_init (g : G) : M (G * Z)%type :=
  pin <- gmalloc ops (g_want g * 2) ;;
  match pin with
  | None => g' <- gz_error ops g Z_MEM_ERROR (Some msg_out_of_memory) ;; ret (g', -1)
  | Some pi =>
      inb <- gfresh ops pi (g_want g * 2) ;;
      let g1 := set_in (mkBuf (Some pi) inb) g in
      if g_direct g1 =? 0 then
        pout <- gmalloc ops (g_want g1) ;;
        match pout with
        | None =>
            gfree ops (Some pi) ;;;
            g' <- gz_error ops g1 Z_MEM_ERROR (Some msg_out_of_memory) ;; ret (g', -1)
        | Some po =>
            outb <- gfresh ops po (g_want g1) ;;
            let g2 := set_out (mkBuf (Some po) outb) g1 in
            r <- gd_init2 ops (g_level g2) (g_strategy g2) ;;
            match r with
            | inr _ =>
                gfree ops (Some po) ;;; gfree ops (Some pi) ;;;
                g' <- gz_error ops g2 Z_MEM_ERROR (Some msg_out_of_memory) ;; ret (g', -1)
            | inl d =>
                (* size = want; avail_out = size; next_out = out; x.next = next_out. strm->next_in = NULL (1.4:
                   in both modes; not tracked while avail_in = 0) *)
                let g3 := set_size (g_want g2) (set_z (ZDef d) g2) in
                ret (set_xnext 0 (set_nout 0 (set_aout (g_size g3) g3)), 0)
            end
        end
      else ret (set_size (g_want g1) g1, 0)
  end.

(* ------------------------------------------------------------------------- *)
(* gz_comp                                                                   *)
(* ------------------------------------------------------------------------- *)

(** [while (strm->next_out > state->x.next)]: write [out] between [x.next] and [next_out], in chunks
    of at most 2^30 bytes; a failed write is Z_ERRNO with strerror(errno).  1.4: each attempt first clears
    [again] (and errno), and a failed write sets [again = BLOCKED(errno)]. *)
Fixpoint gz_wloop (n : nat) (g : G) : M (G * Z)%type :=
  match n with
  | O => unr
  | S n' =>
      let nout := s_nout (g_strm g) in
      let xn := x_next (g_x g) in
      if xn <? nout then
        let put := Z.min (nout - xn) GZ_MAXPUT in
        let ga := set_again 0 g in
        r <- c_write ops (g_fd ga) (lsub (b_data (g_out ga)) xn put) ;;
        match r with
        | inr e =>
            g' <- gz_error ops (set_again (if blocked e then 1 else 0) ga) Z_ERRNO (Some (gstrerror ops e)) ;;
            ret (g', -1)
        | inl writ => gz_wloop n' (set_xnext (xn + writ) ga)
        end
      else ret (g, 0)
  end.

(** The direct (transparent) path: [while (strm->avail_in)] write [next_in] in chunks (1.4: [again] as in
    [gz_wloop]). *)
Fixpoint gz_direct_loop (n : nat) (g : G) : M (G * Z)%type :=
  match n with
  | O => unr
  | S n' =>
      let ain := s_ain (g_strm g) in
      if ain =? 0 then ret (g, 0)
      else
        let put := Z.min ain GZ_MAXPUT in
        let ga := set_again 0 g in
        in_read ga (fun bs =>
        r <- c_write ops (g_fd ga) (firstn (Z.to_nat put) bs) ;;
        match r with
        | inr e =>
            g' <- gz_error ops (set_again (if blocked e then 1 else 0) ga) Z_ERRNO (Some (gstrerror ops e)) ;;
            ret (g', -1)
        | inl writ => gz_direct_loop n' (in_advance writ ga)
        end)
  end.

(** The [do { ... } while (have)] loop: write out the buffer when it is full, or when flushing (for
    Z_FINISH only once deflate said Z_STREAM_END), then run deflate on the input into the rest of
    [out].  [prev] is the previous deflate return code ([ret] in C, Z_OK on entry). *)
Fixpoint gz_dloop (n : nat) (g : G) (flush prev : Z) : M (G * Z)%type :=
  match n with
  | O => unr
  | S n' =>
      let aout := s_aout (g_strm g) in
      '(g2, r2) <-
        (if (aout =? 0) || (negb (flush =? Z_NO_FLUSH) && (negb (flush =? Z_FINISH) || (prev =? Z_STREAM_END)))
         then
           '(g1, r1) <- gz_wloop gfuel g ;;
           if r1 =? -1 then ret (g1, -1)
           else if s_aout (g_strm g1) =? 0 then
             (* avail_out = size; next_out = out; x.next = out *)
             ret (set_xnext 0 (set_nout 0 (set_aout (g_size g1) g1)), 0)
           else ret (g1, 0)
         else ret (g, 0)) ;;
      if r2 =? -1 then ret (g2, -1)
      else
        match s_z (g_strm g2) with
        | ZDef d =>
            in_read g2 (fun inb =>
            let have := s_aout (g_strm g2) in
            let '(d', used, outb, rc) := gd_deflate ops d inb have flush in
            let g3 := out_put outb (in_advance used (set_z (ZDef d') g2)) in
            if rc =? Z_STREAM_ERROR then
              g' <- gz_error ops g3 Z_STREAM_ERROR (Some msg_deflate_corrupt) ;; ret (g', -1)
            else if have - s_aout (g_strm g3) =? 0 then ret (g3, 0)
            else gz_dloop n' g3 flush rc)
        | _ => unr   (* compressing past gz_init: the stream holds its deflate state *)
        end
  end.

(** Compress what is at [next_in] / [avail_in] and write it out; 0, or -1 (write error, or gz_init's
    allocation failure).  Z_FINISH ends the gzip member: the next input starts a new one. *)
Definition gz_comp (g : G) (flush : Z) : M (G * Z)%type :=
  '(g0, r0) <- (if g_size g =? 0 then gz_init g else ret (g, 0)) ;;
  if r0 =? -1 then ret (g0, -1)
  else if negb (g_direct g0 =? 0) then gz_direct_loop gfuel g0
  else
    (* a pending reset: no new member unless there is data to write or a flush (1.4, O2: a flush after a
       completed member starts a new, empty member; 1.3.1 returned at any empty input) *)
    '(g1, stop) <-
      (if negb (g_reset g0 =? 0) then
         if (s_ain (g_strm g0) =? 0) && (flush =? Z_NO_FLUSH) then ret (g0, true)
         else
           match s_z (g_strm g0) with
           | ZDef d => ret (set_reset 0 (set_z (ZDef (gd_reset ops d)) g0), false)
           | _ => unr
           end
       else ret (g0, false)) ;;
    if stop then ret (g1, 0)
    else
      '(g2, r2) <- gz_dloop gfuel g1 flush Z_OK ;;
      if r2 =? -1 then ret (g2, -1)
      else ret (if flush =? Z_FINISH then set_reset 1 g2 else g2, 0).

(* ------------------------------------------------------------------------- *)
(* gz_zero                                                                   *)
(* ------------------------------------------------------------------------- *)

(** 1.4 (gzwrite.c 1.4 l.150-196): [do { ... } while (state->skip)]: compress [min(skip, size)] zeros at a
    time ([memset] only the first time: the zeros stay in [in]); after each [gz_comp] only the zeros it consumed
    count ([n -= avail_in]) in [x.pos] and come off [skip]; a failed [gz_comp] discards the unconsumed fill
    ([avail_in = 0; next_in = in]).  GT_OFF(size) is false: z_off64_t is wider than int. *)
Fixpoint gz_zero_loop (n : nat) (g : G) (first : bool) : M (G * Z)%type :=
  match n with
  | O => unr
  | S n' =>
      let k := if g_size g >? g_skip g then g_skip g else g_size g in
      let g1 := if first then set_inb (lput (b_data (g_in g)) 0 (zrep k 0)) g else g in
      '(g2, r) <- gz_comp (set_src (SrcIn 0) (set_ain k g1)) Z_NO_FLUSH ;;
      let k' := k - s_ain (g_strm g2) in
      let g3 := set_skip14 (g_skip g2 - k') (set_pos (x_pos (g_x g2) + k') g2) in
      if r =? -1 then ret (set_src (SrcIn 0) (set_ain 0 g3), -1)
      else if g_skip g3 =? 0 then ret (g3, 0)
      else gz_zero_loop n' g3 false
  end.

(** Compress [state->skip] (> 0) zeros (a pending forward seek); 0, or -1.  1.4 (O3) first allocates when nothing
    is allocated yet ([size = 0]: gz_init, -1 on failure), as gzio_fuzzer's patched 1.3.1 binary already did. *)
Definition gz_zero (g : G) : M (G * Z)%type :=
  '(g0, r0) <- (if g_size g =? 0 then gz_init g else ret (g, 0)) ;;
  if r0 =? -1 then ret (g0, -1)
  else
    '(g1, r1) <- (if negb (s_ain (g_strm g0) =? 0) then gz_comp g0 Z_NO_FLUSH else ret (g0, 0)) ;;
    if r1 =? -1 then ret (g1, -1) else gz_zero_loop gfuel g1 true.

(** 1.4: [if (state->skip && gz_zero(state) == -1) ...] (the ghost seek is (skip != 0)). *)
Definition gz_seek_pending (g : G) : M (G * Z)%type :=
  if negb (g_skip g =? 0) then gz_zero g else ret (g, 0).

(* ------------------------------------------------------------------------- *)
(* gz_write                                                                  *)
(* ------------------------------------------------------------------------- *)

(** Small writes: copy into [in] after what is there, compressing whenever it fills ([for (;;)]: stop once the
    caller's bytes are all copied).  [Some left]: a [gz_comp] failed with [left] bytes not yet copied. *)
Fixpoint gz_wbuf_loop (n : nat) (g : G) (buf : list Z) (len : Z) : M (G * option Z)%type :=
  match n with
  | O => unr
  | S n' =>
      let g1 := if s_ain (g_strm g) =? 0 then set_src (SrcIn 0) g else g in
      let have := in_off g1 + s_ain (g_strm g1) in
      let copy := Z.min (g_size g1 - have) len in
      let g2 := set_pos (x_pos (g_x g1) + copy)
                  (set_ain (s_ain (g_strm g1) + copy)
                     (set_inb (lput (b_data (g_in g1)) have (lsub buf 0 copy)) g1)) in
      let len' := len - copy in
      if len' =? 0 then ret (g2, None)
      else
        '(g3, r) <- gz_comp g2 Z_NO_FLUSH ;;
        if r =? -1 then ret (g3, Some len')
        else gz_wbuf_loop n' g3 (skipn (Z.to_nat copy) buf) len'
  end.

(** Large writes: compress straight from the caller's buffer, at most UINT_MAX bytes at a time.  1.4: only the
    bytes a [gz_comp] consumed count ([n -= avail_in]); a failure discards the rest of this chunk ([avail_in = 0;
    next_in = in]).  [Some left]: failed with [left] bytes not consumed. *)
Fixpoint gz_wdir_loop (n : nat) (g : G) (len : Z) : M (G * option Z)%type :=
  match n with
  | O => unr
  | S n' =>
      let k := Z.min len UINT_MAX in
      '(g2, r) <- gz_comp (set_ain k g) Z_NO_FLUSH ;;
      let k' := k - s_ain (g_strm g2) in
      let g3 := set_pos (x_pos (g_x g2) + k') g2 in
      let len' := len - k' in
      if r =? -1 then ret (set_src (SrcIn 0) (set_ain 0 g3), Some len')
      else if len' =? 0 then ret (g3, None)
      else gz_wdir_loop n' g3 len'
  end.

(** Write [len] bytes of [buf] (gzwrite.c 1.4 l.198-268); the number written: [len], or on a failed gz_comp the
    bytes consumed if it was a non-blocking stall ([again]), else 0.  1.4 points [next_in] back at [in] after
    the direct loop (success or failure), so no caller's buffer outlives the call (1.3.1's stale-buffer
    corner,     , is gone). *)
Definition gz_write (g : G) (buf : list Z) (len : Z) : M (G * Z)%type :=
  if len =? 0 then ret (g, 0)
  else
    '(g0, r0) <- (if g_size g =? 0 then gz_init g else ret (g, 0)) ;;
    if r0 =? -1 then ret (g0, 0)
    else
      '(g1, r1) <- gz_seek_pending g0 ;;
      if r1 =? -1 then ret (g1, 0)
      else if len <? g_size g1 then
        '(g2, fl) <- gz_wbuf_loop gfuel g1 buf len ;;
        ret (g2, match fl with
                 | None => len
                 | Some lft => if negb (g_again g2 =? 0) then len - lft else 0
                 end)
      else
        '(g2, r2) <- (if negb (s_ain (g_strm g1) =? 0) then gz_comp g1 Z_NO_FLUSH else ret (g1, 0)) ;;
        if r2 =? -1 then ret (g2, 0)
        else
          '(g3, fl) <- gz_wdir_loop gfuel (set_src (SrcUser buf 0) g2) len ;;
          match fl with
          | None => ret (set_src (SrcIn 0) g3, len)
          | Some lft => ret (g3, if negb (g_again g3 =? 0) then len - lft else 0)
          end.

(* ------------------------------------------------------------------------- *)
(* The API                                                                   *)
(* ------------------------------------------------------------------------- *)

(** gzwrite(file, buf, len), [len] unsigned. *)
Definition gzwrite (f : option G) (buf : list Z) (len : Z) : M (option G * Z)%type :=
  match f with
  | None => ret (None, 0)
  | Some g0 =>
      if not_writing g0 then ret (Some g0, 0)
      else
        g <- gz_error ops g0 Z_OK None ;;
        if len >? INT_MAX then   (* (int)len < 0 *)
          g' <- gz_error ops g Z_DATA_ERROR (Some msg_len_not_int) ;; ret (Some g', 0)
        else '(g', r) <- gz_write g buf len ;; ret (Some g', r)
  end.

(** gzfwrite(buf, size, nitems, file): the number of whole items written. *)
Definition gzfwrite (buf : list Z) (size nitems : Z) (f : option G) : M (option G * Z)%type :=
  match f with
  | None => ret (None, 0)
  | Some g0 =>
      if not_writing g0 then ret (Some g0, 0)
      else
        g <- gz_error ops g0 Z_OK None ;;
        let len := (nitems * size) mod 2 ^ 64 in
        if negb (size =? 0) && negb (len / size =? nitems) then
          g' <- gz_error ops g Z_STREAM_ERROR (Some msg_req_not_size_t) ;; ret (Some g', 0)
        else if len =? 0 then ret (Some g, 0)
        else '(g', put) <- gz_write g buf len ;; ret (Some g', put / size)
  end.

(** gzputc(file, c): into [in] directly when there is room, else through gz_write. *)
Definition gzputc (f : option G) (c : Z) : M (option G * Z)%type :=
  match f with
  | None => ret (None, -1)
  | Some g0 =>
      if not_writing g0 then ret (Some g0, -1)
      else
        g <- gz_error ops g0 Z_OK None ;;
        '(g1, r1) <- gz_seek_pending g ;;
        if r1 =? -1 then ret (Some g1, -1)
        else
          let fast :=
            if negb (g_size g1 =? 0) then
              let g2 := if s_ain (g_strm g1) =? 0 then set_src (SrcIn 0) g1 else g1 in
              let have := in_off g2 + s_ain (g_strm g2) in
              if have <? g_size g2 then
                Some (set_pos (x_pos (g_x g2) + 1)
                        (set_ain (s_ain (g_strm g2) + 1)
                           (set_inb (lset1 (b_data (g_in g2)) have (Z.land c 255)) g2)))
              else None
            else None in
          match fast with
          | Some g2 => ret (Some g2, Z.land c 255)
          | None =>
              '(g2, put) <- gz_write g1 [Z.land c 255] 1 ;;
              ret (Some g2, if put =? 1 then Z.land c 255 else -1)
          end
  end.

(** gzputs(file, s), [s] the bytes before the NUL. *)
Definition gzputs (f : option G) (s : list Z) : M (option G * Z)%type :=
  match f with
  | None => ret (None, -1)
  | Some g0 =>
      if not_writing g0 then ret (Some g0, -1)
      else
        g <- gz_error ops g0 Z_OK None ;;
        let len := zlen s in
        if len >? INT_MAX then   (* (int)len < 0 || (unsigned)len != len *)
          g' <- gz_error ops g Z_STREAM_ERROR (Some msg_strlen_not_int) ;; ret (Some g', -1)
        else
          (* 1.4: [len && put == 0 ? -1 : (int)put] (a stalled write returns what was consumed) *)
          '(g', put) <- gz_write g s len ;; ret (Some g', if negb (len =? 0) && (put =? 0) then -1 else put)
  end.

(** 1.4's gz_vacate (gzwrite.c 1.4 l.393-411): if the pending input reaches into the second half of [in]
    ([next_in + avail_in > in + size]; [next_in == NULL] only right after gz_init, with no input), compress it
    (the return code is ignored; [err] tells), and move what a stall left to the start of [in].  The flag:
    the second half is still occupied. *)
Definition gz_vacate (g : G) : M (G * bool)%type :=
  if in_off g + s_ain (g_strm g) <=? g_size g then ret (g, false)
  else
    '(g1, _) <- gz_comp g Z_NO_FLUSH ;;
    if s_ain (g_strm g1) =? 0 then ret (set_src (SrcIn 0) g1, false)
    else
      (* memmove(state->in, strm->next_in, strm->avail_in); next_in = in *)
      let off := in_off g1 in
      let ain := s_ain (g_strm g1) in
      let inb := b_data (g_in g1) in
      ret (set_src (SrcIn 0) (set_inb (lput inb 0 (lsub inb off ain)) g1), ain >? g_size g1).

(** gzvprintf(file, format, va) (gzwrite.c 1.4 l.420-511): vsnprintf into [in] after the pending input (the
    buffer is double size for this).  1.4 vacates the second half before formatting and again after; a stall
    that leaves it occupied answers Z_BUF_ERROR "stalled write on gzprintf" (and drops the new output after
    formatting).  1.3.1 compressed exactly the first half once the input reached [size].  musl's vsnprintf
    first sets [next[0] = 0], then writes at most [size - 1] bytes and a NUL. *)
Definition gzvprintf (f : option G) (fmt : list Z) (args : list gz_arg) : M (option G * Z)%type :=
  match f with
  | None => ret (None, Z_STREAM_ERROR)
  | Some ga =>
      if not_writing ga then ret (Some ga, Z_STREAM_ERROR)
      else
        g <- gz_error ops ga Z_OK None ;;
        '(g0, r0) <- (if g_size g =? 0 then gz_init g else ret (g, 0)) ;;
        if r0 =? -1 then ret (Some g0, g_err g0)
        else
          '(g1, r1) <- gz_seek_pending g0 ;;
          if r1 =? -1 then ret (Some g1, g_err g1)
          else
            '(gv, vr) <- gz_vacate g1 ;;
            if negb (g_err gv =? Z_OK) && vr && negb (g_again gv =? 0) then
              gb <- gz_error ops gv Z_BUF_ERROR (Some msg_stalled_printf) ;; ret (Some gb, g_err gb)
            else if negb (g_err gv =? Z_OK) && (g_again gv =? 0) then ret (Some gv, g_err gv)
            else
              let g2 := if s_ain (g_strm gv) =? 0 then set_src (SrcIn 0) gv else gv in
              let nx := in_off g2 + s_ain (g_strm g2) in
              let sz := g_size g2 in
              let inb1 := lset1 (lset1 (b_data (g_in g2)) (nx + sz - 1) 0) nx 0 in
              let '(inb2, len) :=
                match gvsnprintf ops fmt args with
                | None => (inb1, -1)
                | Some out => (lput inb1 nx (firstn (Z.to_nat (Z.min (zlen out) (sz - 1))) out ++ [0]), zlen out)
                end in
              let g3 := set_inb inb2 g2 in
              if (len =? 0) || (len <? 0) || (len >=? sz) || negb (lget inb2 (nx + sz - 1) =? 0) then
                ret (Some g3, 0)
              else
                let g4 := set_pos (x_pos (g_x g3) + len) (set_ain (s_ain (g_strm g3) + len) g3) in
                '(g5, vr5) <- gz_vacate g4 ;;
                if vr5 then
                  (* discard the unwritten formatted output *)
                  let g6 := set_pos (x_pos (g_x g5) - len) (set_ain (s_ain (g_strm g5) - len) g5) in
                  g7 <- (if negb (g_again g6 =? 0) then gz_error ops g6 Z_BUF_ERROR (Some msg_stalled_printf)
                         else ret g6) ;;
                  ret (Some g7, g_err g7)
                else if negb (g_err g5 =? Z_OK) && (g_again g5 =? 0) then ret (Some g5, g_err g5)
                else ret (Some g5, len)
  end.

Definition gzprintf := gzvprintf.

(** gzflush(file, flush). *)
Definition gzflush (f : option G) (flush : Z) : M (option G * Z)%type :=
  match f with
  | None => ret (None, Z_STREAM_ERROR)
  | Some g0 =>
      if not_writing g0 then ret (Some g0, Z_STREAM_ERROR)
      else
        g <- gz_error ops g0 Z_OK None ;;
        if (flush <? 0) || (flush >? Z_FINISH) then ret (Some g, Z_STREAM_ERROR)
        else
        '(g1, r1) <- gz_seek_pending g ;;
        if r1 =? -1 then ret (Some g1, g_err g1)
        else '(g2, _) <- gz_comp g1 flush ;; ret (Some g2, g_err g2)
  end.

(** gzsetparams(file, level, strategy): flush the pending input with the old parameters (Z_BLOCK),
    then deflateParams (its return code is ignored). *)
Definition gzsetparams (f : option G) (level strategy : Z) : M (option G * Z)%type :=
  match f with
  | None => ret (None, Z_STREAM_ERROR)
  | Some g0 =>
      if not_writing g0 || negb (g_direct g0 =? 0) then ret (Some g0, Z_STREAM_ERROR)
      else
        g <- gz_error ops g0 Z_OK None ;;
        if (level =? g_level g) && (strategy =? g_strategy g) then ret (Some g, Z_OK)
        else
        '(g1, r1) <- gz_seek_pending g ;;
        if r1 =? -1 then ret (Some g1, g_err g1)
        else
          '(g2, r2) <-
            (if negb (g_size g1 =? 0) then
               '(ga, ra) <- (if negb (s_ain (g_strm g1) =? 0) then gz_comp g1 Z_BLOCK else ret (g1, 0)) ;;
               if ra =? -1 then ret (ga, -1)
               else
                 match s_z (g_strm ga) with
                 | ZDef d =>
                     let '(d', outb, _) := gd_params ops d (s_aout (g_strm ga)) level strategy in
                     ret (out_put outb (set_z (ZDef d') ga), 0)
                 | _ => unr
                 end
             else ret (g1, 0)) ;;
          if r2 =? -1 then ret (Some g2, g_err g2)
          else ret (Some (set_strategy strategy (set_level level g2)), Z_OK)
  end.

(** gzclose_w(file): finish the member, free everything, close the file. *)
Definition gzclose_w (f : option G) : M (option G * Z)%type :=
  match f with
  | None => ret (None, Z_STREAM_ERROR)
  | Some g =>
      if negb (g_mode g =? GZ_WRITE) then ret (Some g, Z_STREAM_ERROR)
      else
        '(g1, r1) <- gz_seek_pending g ;;
        let rv1 := if r1 =? -1 then g_err g1 else Z_OK in
        '(g2, r2) <- gz_comp g1 Z_FINISH ;;
        let rv2 := if r2 =? -1 then g_err g2 else rv1 in
        (if negb (g_size g2 =? 0) then
           (if g_direct g2 =? 0 then
              (match s_z (g_strm g2) with
               | ZDef d => _ <- gd_end ops d ;; ret tt
               | _ => unr
               end) ;;;
              gfree ops (b_ptr (g_out g2))
            else ret tt) ;;;
           gfree ops (b_ptr (g_in g2))
         else ret tt) ;;;
        g3 <- gz_error ops g2 Z_OK None ;;
        gfree ops (Some (fst (g_path g3))) ;;;
        rc <- c_close ops (g_fd g3) ;;
        let rv3 := match rc with inr _ => Z_ERRNO | inl _ => rv2 end in
        gfree ops (Some (g_self g3)) ;;;
        ret (None, rv3)
  end.

End Write.
