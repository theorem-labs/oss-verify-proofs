(*                           (round B of the 1.4 top, TrArms route P,           s3): rt14 REPLACE; the proof meets
   the 1.4 HEAD arm of rt14 spec/zmodel/InflateArms (the window-size check before the wbits store).  Edits marked [14]. *)
(* [comment removed for export]































 *)

From Stdlib Require Import ZArith List Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  Prog ZIface InflateState Inftrees InflateFast InflateArms Inflate Uncompr GzHeader.
Import ListNotations.
Local Open Scope Z_scope.

(* ======================================================================== *)
(** ** The lifted world and arm monad *)
(* ======================================================================== *)

Definition hw : Type := (iw * gz_header)%type.

Inductive hres (A : Type) : Type :=
  | HRun (a : A) (x : hw)
  | HLeave (x : hw)
  | HRet (rc : Z) (x : hw).
Arguments HRun {A} _ _.
Arguments HLeave {A} _.
Arguments HRet {A} _ _.

Definition AMH (A : Type) : Type := hw -> hres A.

Definition hret {A} (a : A) : AMH A := fun x => HRun a x.
Definition hbind {A B} (m : AMH A) (f : A -> AMH B) : AMH B :=
  fun x => match m x with
           | HRun a x' => f a x'
           | HLeave x' => HLeave x'
           | HRet rc x' => HRet rc x'
           end.
Definition hleave {A} : AMH A := fun x => HLeave x.

(** run an [InflateArms] action on the [iw] half *)
Definition hlift {A} (m : AM A) : AMH A :=
  fun x => let '(w, h) := x in
           match m w with
           | ARun a w' => HRun a (w', h)
           | ALeave w' => HLeave (w', h)
           | ARet rc w' => HRet rc (w', h)
           end.

Declare Scope amh_scope.
Delimit Scope amh_scope with amh.
Notation "'do' x <- m ; k" := (hbind m (fun x => k))
  (at level 200, x name, m at level 100, k at level 200) : amh_scope.
Notation "m ;; k" := (hbind m (fun _ => k))
  (at level 100, right associativity) : amh_scope.
Local Open Scope amh_scope.

(** state / registers / header accessors inside [AMH] *)
Definition hgs {A} (f : inflate_state -> A) : AMH A := fun x => HRun (f (w_s (fst x))) x.
Definition hgr {A} (f : iregs -> A) : AMH A := fun x => HRun (f (w_r (fst x))) x.
Definition hgw : AMH iw := fun x => HRun (fst x) x.
Definition hus (f : inflate_state -> inflate_state) : AMH unit := hlift (us f).
Definition hur (f : iregs -> iregs) : AMH unit := hlift (ur f).
Definition hgh : AMH gz_header := fun x => HRun (snd x) x.
(** [if (state->head != Z_NULL) <store into *head>] *)
Definition head_upd (f : gz_header -> gz_header) : AMH unit :=
  fun x => let '(w, h) := x in
           if is_head (w_s w) =? 0 then HRun tt x else HRun tt (w, f h).

(* ======================================================================== *)
(** ** The gzip header chain with the [head] stores ([inflate.c:622-806]) *)
(* ======================================================================== *)

Section HeadArms.
  Variable iv : ivariant.
  Variable flush : Z.

  (** [case HCRC:] ([:790-806]) *)
  Definition harm_HCRC : AMH unit :=
    do s <- hgs (fun s => s) ;
    do ok <- (if negb (Z.land (is_flags s) 512 =? 0) then
                hlift (NEEDBITS 16) ;;
                do hold <- hlift HOLD ;
                do s <- hgs (fun s => s) ;
                if negb (Z.land (is_wrap s) 4 =? 0) && negb (hold =? Z.land (is_check s) 65535)
                then hlift (go_bad MSG_header_crc_mismatch) ;; hret false
                else hlift INITBITS ;; hret true
              else hret true) ;
    if ok then
      (* :800-803 if (state->head != Z_NULL) { head->hcrc = (int)((state->flags >> 9) & 1); head->done = 1; } *)
      do s <- hgs (fun s => s) ;
      head_upd (fun h => gzh_set_done (gzh_set_hcrc h (Z.land (Z.shiftr (is_flags s) 9) 1)) 1) ;;
      hlift (set_adler_check icrc32_init) ;;
      hlift (set_mode TYPE)
    else hret tt.

  (** NAME/COMMENT's scan WITH the head store ([:764-770]/[:786-792]):
      [copy = 0; do { len = next[copy++]; if (head && buf && state->length < max)
      buf[state->length++] = len; } while (len && copy < have);] — returns
      [(copy, len, length', buf')] from [(input, next, have, length, buf option, max)];
      the store happens only when [dostore] (head != Z_NULL) and [buf] is Some. *)
  Definition scan_store (input : arr) (next have : Z) (dostore : bool) (length : Z)
             (buf : option (list Z)) (max : Z) : Z * Z * Z * option (list Z) :=
    loopZ have
      (fun st : Z * Z * Z * option (list Z) => let '(copy, _, length, buf) := st in
         let len := arr_get input (next + copy) in
         let copy := wrap32 (copy + 1) in
         let '(length, buf) :=
           match dostore, buf with
           | true, Some l => if length <? max then (wrap32 (length + 1), Some (buf_upd l length [len]))
                             else (length, buf)
           | _, _ => (length, buf)
           end in
         (negb (len =? 0) && (copy <? have), (copy, len, length, buf)))
      (0, 0, length, buf).

  (** the common body of NAME ([flag 0x0800], buffer [name], max [name_max])
      and COMMENT ([flag 0x1000], [comment], [comm_max]); [false] = [goto inf_leave] *)
  Definition hname_like (flag : Z) (getb : gz_header -> option (list Z)) (getmax : gz_header -> Z)
             (setb : gz_header -> option (list Z) -> gz_header) : AMH bool :=
    do s <- hgs (fun s => s) ;
    if negb (Z.land (is_flags s) flag =? 0) then
      do r <- hgr (fun r => r) ;
      if ir_have r =? 0 then hret false
      else
        do w <- hgw ;
        do h <- hgh ;
        let dostore := negb (is_head s =? 0) in
        let '(copy, len, length, buf) :=
          scan_store (ic_input (w_c w)) (ir_next r) (ir_have r) dostore (is_length s) (getb h) (getmax h) in
        (if dostore then head_upd (fun h => setb h buf) ;; hus (fun s => iset_length s length) else hret tt) ;;
        (if hcrc_on s then hlift (crc_input copy) else hret tt) ;;
        hur (fun r => irset_next (irset_have r (wrap32 (ir_have r - copy))) (ir_next r + copy)) ;;
        if negb (len =? 0) then hret false else hret true
    else
      (* else if (state->head != Z_NULL) state->head->name/comment = Z_NULL; *)
      head_upd (fun h => setb h None) ;; hret true.

  (** [case COMMENT:] ([:781-799]) *)
  Definition harm_COMMENT : AMH unit :=
    do ok <- hname_like 4096 gzh_comment gzh_comm_max gzh_set_comment ;
    if ok then hlift (set_mode HCRC) ;; harm_HCRC else hleave.

  (** [case NAME:] ([:759-780]) *)
  Definition harm_NAME : AMH unit :=
    do ok <- hname_like 2048 gzh_name gzh_name_max gzh_set_name ;
    if ok then hus (fun s => iset_length s 0) ;; hlift (set_mode COMMENT) ;; harm_COMMENT else hleave.

  (** [case EXTRA:] ([:735-758]) *)
  Definition harm_EXTRA : AMH unit :=
    do s <- hgs (fun s => s) ;
    do ok <- (if negb (Z.land (is_flags s) 1024 =? 0) then
                do r <- hgr (fun r => r) ;
                let copy := is_length s in
                let copy := if ir_have r <? copy then ir_have r else copy in
                (if negb (copy =? 0) then
                   (* :740-747 if (head != Z_NULL && head->extra != Z_NULL &&
                      (len = head->extra_len - state->length) < head->extra_max)
                      zmemcpy(head->extra + len, next, len + copy > head->extra_max ? head->extra_max - len : copy); *)
                   do h <- hgh ;
                   do w <- hgw ;
                   (if negb (is_head s =? 0) then
                      match gzh_extra h with
                      | Some l =>
                          let len := wrap32 (gzh_extra_len h - is_length s) in
                          if len <? gzh_extra_max h then
                            let n := if gzh_extra_max h <? wrap32 (len + copy) then gzh_extra_max h - len else copy in
                            head_upd (fun h => gzh_set_extra h (Some (buf_upd l len (arr_slice (ic_input (w_c w)) (ir_next r) n))))
                          else hret tt
                      | None => hret tt
                      end
                    else hret tt) ;;
                   (if hcrc_on s then hlift (crc_input copy) else hret tt) ;;
                   hur (fun r => irset_next (irset_have r (wrap32 (ir_have r - copy))) (ir_next r + copy)) ;;
                   hus (fun s => iset_length s (wrap32 (is_length s - copy)))
                 else hret tt) ;;
                do s <- hgs (fun s => s) ;
                if negb (is_length s =? 0) then hret false else hret true
              else hret true) ;
    if ok then hus (fun s => iset_length s 0) ;; hlift (set_mode NAME) ;; harm_NAME else hleave.

  (** [case EXLEN:] ([:721-734]) *)
  Definition harm_EXLEN : AMH unit :=
    do s <- hgs (fun s => s) ;
    (if negb (Z.land (is_flags s) 1024 =? 0) then
       hlift (NEEDBITS 16) ;;
       do hold <- hlift HOLD ;
       hus (fun s => iset_length s (wrap32 hold)) ;;
       (* :726-727 if (head) head->extra_len = (unsigned)hold; *)
       head_upd (fun h => gzh_set_extra_len h (wrap32 hold)) ;;
       (if hcrc_on s then hlift (CRC2 hold) else hret tt) ;;
       hlift INITBITS
     else
       (* :730-731 else if (head) head->extra = Z_NULL; *)
       head_upd (fun h => gzh_set_extra h None)) ;;
    hlift (set_mode EXTRA) ;; harm_EXTRA.

  (** [case OS:] ([:709-720]) *)
  Definition harm_OS : AMH unit :=
    hlift (NEEDBITS 16) ;;
    do hold <- hlift HOLD ;
    do s <- hgs (fun s => s) ;
    (* :711-714 if (head) { head->xflags = (int)(hold & 0xff); head->os = (int)(hold >> 8); } *)
    head_upd (fun h => gzh_set_os (gzh_set_xflags h (Z.land hold 255)) (swrap32 (Z.shiftr hold 8))) ;;
    (if hcrc_on s then hlift (CRC2 hold) else hret tt) ;;
    hlift INITBITS ;;
    hlift (set_mode EXLEN) ;; harm_EXLEN.

  (** [case TIME:] ([:699-708]) *)
  Definition harm_TIME : AMH unit :=
    hlift (NEEDBITS 32) ;;
    do hold <- hlift HOLD ;
    do s <- hgs (fun s => s) ;
    (* :701-702 if (head) head->time = hold; *)
    head_upd (fun h => gzh_set_time h hold) ;;
    (if hcrc_on s then hlift (CRC4 hold) else hret tt) ;;
    hlift INITBITS ;;
    hlift (set_mode OS) ;; harm_OS.

  (** [case FLAGS:] ([:679-698]) *)
  Definition harm_FLAGS : AMH unit :=
    hlift (NEEDBITS 16) ;;
    do hold <- hlift HOLD ;
    hus (fun s => iset_flags s (swrap32 hold)) ;;
    do s <- hgs (fun s => s) ;
    if negb (Z.land (is_flags s) 255 =? Z_DEFLATED) then hlift (go_bad MSG_unknown_compression_method)
    else if negb (Z.land (is_flags s) 57344 =? 0) then hlift (go_bad MSG_unknown_header_flags_set)
    else
      (* :692-693 if (head) head->text = (int)((hold >> 8) & 1); *)
      head_upd (fun h => gzh_set_text h (Z.land (Z.shiftr hold 8) 1)) ;;
      (if hcrc_on s then hlift (CRC2 hold) else hret tt) ;;
      hlift INITBITS ;;
      hlift (set_mode TIME) ;; harm_TIME.

  (** [case HEAD:] ([:622-676]) — [InflateArms.arm_HEAD] plus [:640-641]
      [if (state->head != Z_NULL) state->head->done = -1;] on the non-gzip path *)
  Definition harm_HEAD : AMH unit :=
    do s <- hgs (fun s => s) ;
    if is_wrap s =? 0 then hlift (set_mode TYPEDO)
    else
      hlift (NEEDBITS 16) ;;
      do hold <- hlift HOLD ;
      if negb (Z.land (is_wrap s) 2 =? 0) && (hold =? 35615) then
        (if is_wbits s =? 0 then hus (fun s => iset_wbits s 15) else hret tt) ;;
        hus (fun s => iset_check s icrc32_init) ;;
        hlift (CRC2 hold) ;;
        hlift INITBITS ;;
        hlift (set_mode FLAGS)
      else
        head_upd (fun h => gzh_set_done h (-1)) ;;
        do b8 <- hlift (BITS 8) ;
        if (Z.land (is_wrap s) 1 =? 0) ||
           negb ((wrap64 (shl32 b8 8 + Z.shiftr hold 8)) mod 31 =? 0)
        then hlift (go_bad MSG_incorrect_header_check)
        else
          do b4 <- hlift (BITS 4) ;
          if negb (b4 =? Z_DEFLATED) then hlift (go_bad MSG_unknown_compression_method)
          else
            hlift (DROPBITS 4) ;;
            do b4 <- hlift (BITS 4) ;
            let len := b4 + 8 in
            if iv_16 iv then (
              (* iv_16, the header check (zlib patch 20): `if (len > 15 || (state->wbits != 0 && len > state->wbits))`
                 comes first, and `if (state->wbits == 0) state->wbits = len;` only after it *)
              do s <- hgs (fun s => s) ;
              if (15 <? len) || (negb (is_wbits s =? 0) && (is_wbits s <? len)) then hlift (go_bad MSG_invalid_window_size)
              else
                (if is_wbits s =? 0 then hus (fun s => iset_wbits s len) else hret tt) ;;
                hlift (aux iv (fun s => iset_dmax s (shl32 1 len))) ;;
                hus (fun s => iset_flags s 0) ;;
                hlift (set_adler_check iadler32_init) ;;
                do hold <- hlift HOLD ;
                hlift (set_mode (if negb (Z.land hold 512 =? 0) then DICTID else TYPE)) ;;
                hlift INITBITS)
            else
            (* [14]                           (route P): zlib 1.4 (inflate.c l.548-554) checks the window size first
               and stores wbits := len only after it, in every variant, as InflateArms.arm_HEAD *)
            do s <- hgs (fun s => s) ;
            if (15 <? len) || (negb (is_wbits s =? 0) && (is_wbits s <? len)) then hlift (go_bad MSG_invalid_window_size)
            else
              (if is_wbits s =? 0 then hus (fun s => iset_wbits s len) else hret tt) ;;
              hlift (aux iv (fun s => iset_dmax s (shl32 1 len))) ;;
              hus (fun s => iset_flags s 0) ;;
              hlift (set_adler_check iadler32_init) ;;
              do hold <- hlift HOLD ;
              hlift (set_mode (if negb (Z.land hold 512 =? 0) then DICTID else TYPE)) ;;
              hlift INITBITS.

  (** the [switch]: header modes here, everything else [InflateArms.dispatch] *)
  Definition dispatch_h : AMH unit :=
    do s <- hgs (fun s => s) ;
    let m := is_mode s in
    if m =? HEAD then harm_HEAD
    else if m =? FLAGS then harm_FLAGS
    else if m =? TIME then harm_TIME
    else if m =? OS then harm_OS
    else if m =? EXLEN then harm_EXLEN
    else if m =? EXTRA then harm_EXTRA
    else if m =? NAME then harm_NAME
    else if m =? COMMENT then harm_COMMENT
    else if m =? HCRC then harm_HCRC
    else hlift (dispatch iv flush).

  (** [for (;;) switch (state->mode)]: same fuel as [InflateArms.inf_loop] *)
  Definition inf_loop_h (x : hw) : istop * hw :=
    iterZ (64 * (ic_avail_in (w_c (fst x)) + ic_avail_out (w_c (fst x)) + 64))
      (fun x => match dispatch_h x with
                | HRun _ x' => inl x'
                | HLeave x' => inr (SLeave, x')
                | HRet rc x' => inr (SRet rc, x')
                end)
      (fun x => (SLeave, x)) x.
End HeadArms.

(* ======================================================================== *)
(** ** [inf_leave] in the ext-base order, [inflate], [uncompress2] *)
(* ======================================================================== *)

Section WithHooks.
  Variable iv : ivariant.
  Context {St : Type}.
  Variable hooks : zhooks St.
  Local Open Scope sm_scope.

  (** [inf_leave:] ([inflate.c:1242-1262] of ext-base = 1.3.1 + default patch 0001):
  <<
    RESTORE();
    in -= strm->avail_in; out -= strm->avail_out;
    strm->total_in += in; strm->total_out += out; state->total += out;
    if ((state->wrap & 4) && out) strm->adler = state->check = UPDATE_CHECK(state->check, strm->next_out - out, out);
    strm->data_type = (int)state->bits + (state->last ? 64 : 0) + (state->mode == TYPE ? 128 : 0) +
                      (state->mode == LEN_ || state->mode == COPY_ ? 256 : 0);
    if (state->wsize || (out && state->mode < BAD && (state->mode < CHECK || flush != Z_FINISH)))
        if (updatewindow(strm, strm->next_out, out)) { state->mode = MEM; return Z_MEM_ERROR; }
    if (((in == 0 && out == 0) || flush == Z_FINISH) && ret == Z_OK) ret = Z_BUF_ERROR;
    return ret;
  >> *)
  Definition inf_leave_h (flush : Z) (w : iw) : SM St (inflate_state * ZRet) :=
    let w := RESTORE w in
    let s := w_s w in let c := w_c w in let r := w_r w in
    let in_ := wrap32 (ir_in r - ic_avail_in c) in
    let out := wrap32 (ir_out r - ic_avail_out c) in
    let c := icset_total_in c (wrap64 (ic_total_in c + in_)) in
    let c := icset_total_out c (wrap64 (ic_total_out c + out)) in
    let s := iset_total s (wrap64 (is_total s + out)) in
    let '(s, c) :=
      if negb (Z.land (is_wrap s) 4 =? 0) && negb (out =? 0) then
        let v := UPDATE_CHECK_bytes s (is_check s)
                   (arr_slice (ic_outbuf c) (ic_next_out c - out) out) in
        (iset_check s v, icset_adler c v)
      else (s, c) in
    let c := icset_data_type c
               (is_bits s + (if negb (is_last s =? 0) then 64 else 0) +
                (if is_mode s =? TYPE then 128 else 0) +
                (if (is_mode s =? LEN_) || (is_mode s =? COPY_) then 256 else 0)) in
    do so <- (if negb (is_wsize s =? 0) ||
                 (negb (out =? 0) && (is_mode s <? BAD) &&
                  ((is_mode s <? CHECK) || negb (flush =? Z_FINISH)))
              then updatewindow hooks s (ic_outbuf c) (ic_next_out c) out
              else sret (Some s)) ;
    match so with
    | None => let s := iset_mode s MEM in sret (s, zret_of_icall c Z_MEM_ERROR)
    | Some s =>
        let ret := if (((in_ =? 0) && (out =? 0)) || (flush =? Z_FINISH)) && (ir_ret r =? Z_OK)
                   then Z_BUF_ERROR else ir_ret r in
        sret (s, zret_of_icall c ret)
    end.

  (** [inflate(strm, flush)] with the gz_header struct [hd] behind [state->head]
      -> [((state, ZRet), hd')] *)
  Definition inflate_hm (s : inflate_state) (zc : ZCall) (flush : Z) (hd : gz_header)
    : SM St ((inflate_state * ZRet) * gz_header) :=
    let c := icall_of_zcall zc in
    if inflateStateCheck s then sret ((s, zret_of_icall c Z_STREAM_ERROR), hd)
    else
      let s := if is_mode s =? TYPE then iset_mode s TYPEDO else s in
      let w := mkW s c (mkIR 0 0 0 0 0 0 0 0 Z_OK) in
      let w := LOAD w in
      let w := wset_r w (irset_ret (irset_out (irset_in (w_r w) (ir_have (w_r w))) (ir_left (w_r w))) Z_OK) in
      let '(stop, x) := inf_loop_h iv flush (w, hd) in
      let '(w, hd) := x in
      match stop with
      | SRet rc => sret ((w_s w, zret_of_icall (w_c w) rc), hd)
      | SLeave => do r <- inf_leave_h flush w ; sret (r, hd)
      end.

  (** the head-less call shape of [Inflate.inflate_m] ([is_head s = 0]: the
      header value is irrelevant) *)
  Definition inflate_h0 (s : inflate_state) (zc : ZCall) (flush : Z) : SM St (inflate_state * ZRet) :=
    do r <- inflate_hm s zc flush gz_header_zero ; sret (fst r).

  (* ---- uncompress2 over inflate_h0 ([uncompr.c], = [Uncompr.v] verbatim otherwise) ---- *)
  Definition uncompress2_hbody (source : list Z) (x : u2st) : SM St u2st :=
    let '(avail_out, lft) :=
      if u2_avail_out x =? 0 then
        let ao := if U2_MAX <? u2_left x then U2_MAX else wrap32 (u2_left x) in
        (ao, wrap64 (u2_left x - ao))
      else (u2_avail_out x, u2_left x) in
    let '(avail_in, len) :=
      if u2_avail_in x =? 0 then
        let ai := if U2_MAX <? u2_len x then U2_MAX else wrap32 (u2_len x) in
        (ai, wrap64 (u2_len x - ai))
      else (u2_avail_in x, u2_len x) in
    let zc := mkZCall (zfirstn avail_in (zskipn (u2_in_pos x) source)) avail_out (u2_z x) in
    do r <- inflate_h0 (u2_s x) zc Z_NO_FLUSH ;
    let '(s, zr) := r in
    sret (mkU2 s (zr_strm zr) len lft (u2_in_pos x + zr_consumed zr)
               (wrap32 (avail_in - zr_consumed zr)) (wrap32 (avail_out - zlength (zr_output zr)))
               (List.rev_append (zr_output zr) (u2_out_rev x)) (zr_rc zr)).

  Definition uncompress2_hloop (source : list Z) (fuel : Z) (x : u2st) : SM St u2st :=
    sloopZ fuel (fun x => do x' <- uncompress2_hbody source x ;
                          sret (u2_err x' =? Z_OK, x')) x.

  (** [uncompress2(dest, &destLen, source, &sourceLen)] -> [(rc, written, *destLen, *sourceLen)];
      [uncompress] = the same ignoring the last component ([uncompr.c:86-89]). *)
  (* zlib 1.4 (model move M3, board                  ;        wrote the body, the lead lays it): the body is
     [Uncompr.uncompress2_m]'s 1.4 text (uncompr.c 1.4 l.29-82, uncompress2_z and its uLong wrapper) over the hooked
     loop. Against the 1.3.1 body this had until now:
     - no       byte: a zero destLen runs inflate with no room (1.3.1 decoded one byte into a local buffer);
     - on an inflateInit failure *destLen is untouched (1.3.1 had already zeroed it when destLen > 0);
     - the result: len := unused input, left := unused room, *sourceLen -= len, *destLen -= left;
     - Z_BUF_ERROR becomes Z_DATA_ERROR iff all input was consumed (1.3.1: iff room was left).
     Read from the 1.4 images (UBSan uncompress2_z: `*destLen - (left + avail_out)` stored at +0x134 .. +0x13c; the
     rc `xor a1,a0,-5 ; or a1,a1,s3 ; bnez` at +0x160 with s3 = len + avail_in). The NULL-pointer checks
     (Z_STREAM_ERROR) are outside this list-level model: the arm passes real buffers. *)
  Definition uncompress2_hm (destLen : Z) (source : list Z) (sourceLen : Z)
    : SM St (Z * list Z * Z * Z) :=
    let len := sourceLen in
    let left := destLen in
    do ri <- inflateInit2_m iv hooks (mkZCall [] 0 zstrm0) DEF_WBITS ;
    let '(os, r) := ri in
    match os with
    | None => sret (zr_rc r, [], destLen, sourceLen)
    | Some s =>
        let x0 := mkU2 s (zr_strm r) len left 0 0 0 [] Z_OK in
        do x <- uncompress2_hloop source (destLen + sourceLen + 4) x0 ;
        let len' := wrap64 (u2_len x + u2_avail_in x) in
        let left' := wrap64 (u2_left x + u2_avail_out x) in
        let sourceLen_out := wrap64 (sourceLen - len') in
        let destLen_out := wrap64 (destLen - left') in
        do _ <- inflateEnd_m hooks (u2_s x) (mkZCall [] 0 (u2_z x)) ;
        let err := u2_err x in
        let rc := if err =? Z_STREAM_END then Z_OK
                  else if err =? Z_NEED_DICT then Z_DATA_ERROR
                  else if (err =? Z_BUF_ERROR) && (len' =? 0) then Z_DATA_ERROR
                  else err in
        sret (rc, List.rev_append (u2_out_rev x) [], destLen_out, sourceLen_out)
    end.
End WithHooks.
