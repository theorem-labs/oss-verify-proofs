(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: relocate InflateHead to the zlib scripted driver library from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Z/Inflate.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From Stdlib Require Import ZArith List Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import
  Prog ZIface InflateState Inftrees InflateFast InflateArms Inflate Uncompr GzHeader.
Import ListNotations.
Local Open Scope Z_scope.

 
 
 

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

 
Definition hgs {A} (f : inflate_state -> A) : AMH A := fun x => HRun (f (w_s (fst x))) x.
Definition hgr {A} (f : iregs -> A) : AMH A := fun x => HRun (f (w_r (fst x))) x.
Definition hgw : AMH iw := fun x => HRun (fst x) x.
Definition hus (f : inflate_state -> inflate_state) : AMH unit := hlift (us f).
Definition hur (f : iregs -> iregs) : AMH unit := hlift (ur f).
Definition hgh : AMH gz_header := fun x => HRun (snd x) x.
 
Definition head_upd (f : gz_header -> gz_header) : AMH unit :=
  fun x => let '(w, h) := x in
           if is_head (w_s w) =? 0 then HRun tt x else HRun tt (w, f h).

 
 
 

Section HeadArms.
  Variable iv : ivariant.
  Variable flush : Z.

   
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
       
      do s <- hgs (fun s => s) ;
      head_upd (fun h => gzh_set_done (gzh_set_hcrc h (Z.land (Z.shiftr (is_flags s) 9) 1)) 1) ;;
      hlift (set_adler_check icrc32_init) ;;
      hlift (set_mode TYPE)
    else hret tt.

  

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
       
      head_upd (fun h => setb h None) ;; hret true.

   
  Definition harm_COMMENT : AMH unit :=
    do ok <- hname_like 4096 gzh_comment gzh_comm_max gzh_set_comment ;
    if ok then hlift (set_mode HCRC) ;; harm_HCRC else hleave.

   
  Definition harm_NAME : AMH unit :=
    do ok <- hname_like 2048 gzh_name gzh_name_max gzh_set_name ;
    if ok then hus (fun s => iset_length s 0) ;; hlift (set_mode COMMENT) ;; harm_COMMENT else hleave.

   
  Definition harm_EXTRA : AMH unit :=
    do s <- hgs (fun s => s) ;
    do ok <- (if negb (Z.land (is_flags s) 1024 =? 0) then
                do r <- hgr (fun r => r) ;
                let copy := is_length s in
                let copy := if ir_have r <? copy then ir_have r else copy in
                (if negb (copy =? 0) then
                   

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

   
  Definition harm_EXLEN : AMH unit :=
    do s <- hgs (fun s => s) ;
    (if negb (Z.land (is_flags s) 1024 =? 0) then
       hlift (NEEDBITS 16) ;;
       do hold <- hlift HOLD ;
       hus (fun s => iset_length s (wrap32 hold)) ;;
        
       head_upd (fun h => gzh_set_extra_len h (wrap32 hold)) ;;
       (if hcrc_on s then hlift (CRC2 hold) else hret tt) ;;
       hlift INITBITS
     else
        
       head_upd (fun h => gzh_set_extra h None)) ;;
    hlift (set_mode EXTRA) ;; harm_EXTRA.

   
  Definition harm_OS : AMH unit :=
    hlift (NEEDBITS 16) ;;
    do hold <- hlift HOLD ;
    do s <- hgs (fun s => s) ;
     
    head_upd (fun h => gzh_set_os (gzh_set_xflags h (Z.land hold 255)) (swrap32 (Z.shiftr hold 8))) ;;
    (if hcrc_on s then hlift (CRC2 hold) else hret tt) ;;
    hlift INITBITS ;;
    hlift (set_mode EXLEN) ;; harm_EXLEN.

   
  Definition harm_TIME : AMH unit :=
    hlift (NEEDBITS 32) ;;
    do hold <- hlift HOLD ;
    do s <- hgs (fun s => s) ;
     
    head_upd (fun h => gzh_set_time h hold) ;;
    (if hcrc_on s then hlift (CRC4 hold) else hret tt) ;;
    hlift INITBITS ;;
    hlift (set_mode OS) ;; harm_OS.

   
  Definition harm_FLAGS : AMH unit :=
    hlift (NEEDBITS 16) ;;
    do hold <- hlift HOLD ;
    hus (fun s => iset_flags s (swrap32 hold)) ;;
    do s <- hgs (fun s => s) ;
    if negb (Z.land (is_flags s) 255 =? Z_DEFLATED) then hlift (go_bad MSG_unknown_compression_method)
    else if negb (Z.land (is_flags s) 57344 =? 0) then hlift (go_bad MSG_unknown_header_flags_set)
    else
       
      head_upd (fun h => gzh_set_text h (Z.land (Z.shiftr hold 8) 1)) ;;
      (if hcrc_on s then hlift (CRC2 hold) else hret tt) ;;
      hlift INITBITS ;;
      hlift (set_mode TIME) ;; harm_TIME.

  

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

   
  Definition inf_loop_h (x : hw) : istop * hw :=
    iterZ (64 * (ic_avail_in (w_c (fst x)) + ic_avail_out (w_c (fst x)) + 64))
      (fun x => match dispatch_h x with
                | HRun _ x' => inl x'
                | HLeave x' => inr (SLeave, x')
                | HRet rc x' => inr (SRet rc, x')
                end)
      (fun x => (SLeave, x)) x.
End HeadArms.

 
 
 

Section WithHooks.
  Variable iv : ivariant.
  Context {St : Type}.
  Variable hooks : zhooks St.
  Local Open Scope sm_scope.

  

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

  

  Definition inflate_h0 (s : inflate_state) (zc : ZCall) (flush : Z) : SM St (inflate_state * ZRet) :=
    do r <- inflate_hm s zc flush gz_header_zero ; sret (fst r).

   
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
