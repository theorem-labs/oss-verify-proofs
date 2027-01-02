(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: relocate InfBack to the zlib scripted driver library from projects/zlib/example_small_fuzzer/proofs/lib/plain_halts_any_exit/Z/InflateFast.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From Stdlib Require Import ZArith List Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog ZIface InflateState Inftrees InflateFast
  InflateArms Inflate.
Import ListNotations.
Local Open Scope Z_scope.

 
 
 
Section AMPart.
Local Open Scope am_scope.

 
Definition back_type_am : AM unit :=
  do s <- gs (fun s => s) ;
  if negb (is_last s =? 0) then BYTEBITS ;; set_mode DONE
  else
    NEEDBITS 3 ;;
    do b <- BITS 1 ;
    us (fun s => iset_last s b) ;;
    DROPBITS 1 ;;
    do t <- BITS 2 ;
    (if t =? 0 then set_mode STORED
     else if t =? 1 then us fixedtables ;; set_mode LEN
     else if t =? 2 then set_mode TABLE
     else go_bad MSG_invalid_block_type) ;;
    DROPBITS 2.



Definition back_stored_am : AM bool :=
  BYTEBITS ;;
  NEEDBITS 32 ;;
  do hold <- HOLD ;
  if negb (Z.land hold 65535 =? Z.lxor (Z.shiftr hold 16) 65535)
  then go_bad MSG_invalid_stored_block_lengths ;; aret false
  else us (fun s => iset_length s (Z.land hold 65535)) ;; INITBITS ;; aret true.



Definition back_table_am : AM bool :=
  NEEDBITS 14 ;;
  do v <- BITS 5 ; us (fun s => iset_nlen s (v + 257)) ;; DROPBITS 5 ;;
  do v <- BITS 5 ; us (fun s => iset_ndist s (v + 1)) ;; DROPBITS 5 ;;
  do v <- BITS 4 ; us (fun s => iset_ncode s (v + 4)) ;; DROPBITS 4 ;;
  do s <- gs (fun s => s) ;
  if (286 <? is_nlen s) || (30 <? is_ndist s) then go_bad MSG_too_many_length_or_distance_symbols ;; aret false
  else
    us (fun s => iset_have s 0) ;;
    lenlens_while1 19%nat ;;
    lenlens_while2 19%nat ;;
    do s <- gs (fun s => s) ;
    let '(ret, tbl, next, lenbits, work) :=
      inflate_table CODES (is_lens s) 0 19 (is_codes s) 0 7 (is_work s) in
    us (fun s => iset_work (iset_lenbits (iset_next (iset_lencode (iset_codes s tbl) (CDyn 0)) next) lenbits) work) ;;
    ur (fun r => irset_ret r ret) ;;
    if negb (ret =? 0) then go_bad MSG_invalid_code_lengths_set ;; aret false
    else us (fun s => iset_have s 0) ;; aret true.



Definition back_tables_am : AM unit :=
  do s <- gs (fun s => s) ;
  if is_mode s =? BAD then aret tt
  else if arr_get (is_lens s) 256 =? 0 then go_bad MSG_invalid_code_missing_end_of_block
  else
    let '(ret, tbl, next, lenbits, work) :=
      inflate_table LENS (is_lens s) 0 (is_nlen s) (is_codes s) 0 9 (is_work s) in
    us (fun s => iset_work (iset_lenbits (iset_next (iset_lencode (iset_codes s tbl) (CDyn 0)) next) lenbits) work) ;;
    ur (fun r => irset_ret r ret) ;;
    if negb (ret =? 0) then go_bad MSG_invalid_literal_lengths_set
    else
      do s <- gs (fun s => s) ;
      let '(ret, tbl, next, distbits, work) :=
        inflate_table DISTS (is_lens s) (is_nlen s) (is_ndist s) (is_codes s) (is_next s) 6 (is_work s) in
      us (fun s => iset_work (iset_distbits (iset_next (iset_distcode (iset_codes s tbl) (CDyn (is_next s))) next) distbits) work) ;;
      ur (fun r => irset_ret r ret) ;;
      if negb (ret =? 0) then go_bad MSG_invalid_distances_set
      else set_mode LEN.



Definition back_lsym_am : AM Z :=
  do s <- gs (fun s => s) ;
  do h1 <- DECODE1 (is_lencode s) (is_lenbits s) ;
  do here <- (if negb (code_op h1 =? 0) && (Z.land (code_op h1) 240 =? 0)
              then do h2 <- DECODE2 (is_lencode s) h1 ; DROPBITS (code_bits h1) ;; aret h2
              else aret h1) ;
  DROPBITS (code_bits here) ;;
  us (fun s => iset_length s (code_val here)) ;;
  aret here.

 
Definition back_extra_am (add : inflate_state -> Z -> inflate_state) : AM unit :=
  do s <- gs (fun s => s) ;
  if is_extra s =? 0 then aret tt
  else
    NEEDBITS (is_extra s) ;;
    do v <- BITS (is_extra s) ;
    us (fun s => add s v) ;;
    DROPBITS (is_extra s).



Definition back_dist_am (op : Z) : AM bool :=
  us (fun s => iset_extra s (Z.land op 15)) ;;
  back_extra_am (fun s v => iset_length s (is_length s + v)) ;;
  do s <- gs (fun s => s) ;
  do h1 <- DECODE1 (is_distcode s) (is_distbits s) ;
  do here <- (if Z.land (code_op h1) 240 =? 0
              then do h2 <- DECODE2 (is_distcode s) h1 ; DROPBITS (code_bits h1) ;; aret h2
              else aret h1) ;
  DROPBITS (code_bits here) ;;
  if negb (Z.land (code_op here) 64 =? 0) then go_bad MSG_invalid_distance_code ;; aret false
  else
    us (fun s => iset_offset s (code_val here)) ;;
    us (fun s => iset_extra s (Z.land (code_op here) 15)) ;;
    back_extra_am (fun s v => iset_offset s (is_offset s + v)) ;;
    do s <- gs (fun s => s) ;
    do left <- gr ir_left ;
    if is_wsize s - (if is_whave s <? is_wsize s then left else 0) <? is_offset s
    then go_bad MSG_invalid_distance_too_far_back ;; aret false
    else aret true.

End AMPart.

 
 
 

 
Definition set_ret (w : iw) (rc : Z) : iw := wset_r w (irset_ret (w_r w) rc).

 
Definition rest_in (w : iw) : list Z := arr_slice (ic_input (w_c w)) (ir_next (w_r w)) (ir_have (w_r w)).

 
Definition refill (w : iw) (bytes : list Z) : iw :=
  let ins := rest_in w ++ bytes in
  wset_r (wset_c w (icset_input (w_c w) (arr_of_list ins))) (irset_have (irset_next (w_r w) 0) (zlength ins)).

 
Definition null_in (w : iw) : iw :=
  wset_r (wset_c w (icset_input (w_c w) (arr_of_list []))) (irset_have (irset_next (w_r w) 0) 0).

 
Fixpoint copy_self_nat (a : arr) (from to : Z) (n : nat) : arr :=
  match n with
  | O => a
  | S k => copy_self_nat (arr_set a to (arr_get a from)) (from + 1) (to + 1) k
  end.
Definition copy_self (a : arr) (from to n : Z) : arr := copy_self_nat a from to (Z.to_nat n).

 
Definition put_byte (w : iw) (v : Z) : iw :=
  let s := w_s w in let r := w_r w in
  mkW (iset_window s (arr_set (is_window s) (ir_put r) (Z.land v 255))) (w_c w)
      (irset_left (irset_put r (ir_put r + 1)) (wrap32 (ir_left r - 1))).

 
Definition stored_copy (w : iw) : iw :=
  let s := w_s w in let c := w_c w in let r := w_r w in
  let copy := Z.min (Z.min (is_length s) (ir_have r)) (ir_left r) in
  let win := arr_blit (is_window s) (ir_put r) (ic_input c) (ir_next r) copy in
  mkW (iset_length (iset_window s win) (wrap32 (is_length s - copy))) c
      (irset_left (irset_put (irset_have (irset_next r (ir_next r + copy)) (wrap32 (ir_have r - copy)))
                             (ir_put r + copy))
                  (wrap32 (ir_left r - copy))).



Definition match_copy_trip (w : iw) : iw :=
  let s := w_s w in let r := w_r w in
  let c0 := wrap32 (is_wsize s - is_offset s) in
  let '(from, copy) :=
    if c0 <? ir_left r then (ir_put r + c0, wrap32 (ir_left r - c0)) else (ir_put r - is_offset s, ir_left r) in
  let copy := if is_length s <? copy then is_length s else copy in
  let s := iset_length s (wrap32 (is_length s - copy)) in
  mkW (iset_window s (copy_self (is_window s) from (ir_put r) copy)) (w_c w)
      (irset_left (irset_put r (ir_put r + copy)) (wrap32 (ir_left r - copy))).





Definition cp1_bk (x : ffx) (f : ffs) : ffs :=
  let v := match f_from f with
           | FWin i => arr_get (f_ob f) i    
           | FOut i => arr_get (f_ob f) i
           end in
  let f := fset_ob f (arr_set (f_ob f) (f_out f) v) in
  let f := fset_out f (f_out f + 1) in
  fset_from f (from_succ (f_from f)).

 
Definition copy_op_bk (x : ffx) (f : ffs) : ffs :=
  loopZ (f_op f)
    (fun f => let f := cp1_bk x f in
              let f := fset_op f (wrap32 (f_op f - 1)) in
              (negb (f_op f =? 0), f)) f.

 
Definition copy_while3_bk (x : ffx) (f : ffs) : ffs :=
  loopZ (f_len f)
    (fun f => if 2 <? f_len f then
                let f := cp1_bk x (cp1_bk x (cp1_bk x f)) in
                (true, fset_len f (wrap32 (f_len f - 3)))
              else (false, f)) f.

 
Definition copy_do3_bk (x : ffx) (f : ffs) : ffs :=
  loopZ (f_len f + 1)
    (fun f => let f := cp1_bk x (cp1_bk x (cp1_bk x f)) in
              let f := fset_len f (wrap32 (f_len f - 3)) in
              (2 <? f_len f, f)) f.

 
Definition copy_tail_bk (x : ffx) (f : ffs) : ffs :=
  if negb (f_len f =? 0) then
    let f := cp1_bk x f in
    if 1 <? f_len f then cp1_bk x f else f
  else f.

 
Fixpoint dodist_bk (k : nat) (x : ffx) (s : inflate_state) (here : Z) (f : ffs) : fstep :=
  match k with
  | O => FCont f  
  | S k' =>
     
    let op := code_bits here in
    let f := fdrop f op in
    let op := code_op here in
    if negb (Z.land op 16 =? 0) then
       
      let f := fset_dist f (code_val here) in
      let op := Z.land op 15 in
      let f := if f_bits f <? op then
                 let f := fpull x f in
                 if f_bits f <? op then fpull x f else f
               else f in
      let f := fset_dist f (wrap32 (f_dist f + Z.land (wrap32 (f_hold f)) (zmask op))) in
      let f := fdrop f op in
       
      let op := wrap32 (f_out f - x_beg x) in
      if op <? f_dist f then
         
        let op := wrap32 (f_dist f - op) in
        if (x_whave x <? op) && negb (x_sane x =? 0) then
          FBreak (fset_op f op) BAD (Some MSG_invalid_distance_too_far_back)
        else
        let f := fset_op f op in
         
        let f :=
          if x_wnext x =? 0 then
             
            let f := fset_from f (FWin (x_wsize x - f_op f)) in
            if f_op f <? f_len f then
              let f := fset_len f (wrap32 (f_len f - f_op f)) in
              let f := copy_op_bk x f in
              fset_from f (FOut (f_out f - f_dist f))
            else f
          else if x_wnext x <? f_op f then
             
            let f := fset_from f (FWin (x_wsize x + x_wnext x - f_op f)) in
            let f := fset_op f (wrap32 (f_op f - x_wnext x)) in
            if f_op f <? f_len f then
              let f := fset_len f (wrap32 (f_len f - f_op f)) in
              let f := copy_op_bk x f in
              let f := fset_from f (FWin 0) in
              if x_wnext x <? f_len f then
                let f := fset_op f (x_wnext x) in
                let f := fset_len f (wrap32 (f_len f - f_op f)) in
                let f := copy_op_bk x f in
                fset_from f (FOut (f_out f - f_dist f))
              else f
            else f
          else
             
            let f := fset_from f (FWin (x_wnext x - f_op f)) in
            if f_op f <? f_len f then
              let f := fset_len f (wrap32 (f_len f - f_op f)) in
              let f := copy_op_bk x f in
              fset_from f (FOut (f_out f - f_dist f))
            else f in
         
        let f := copy_while3_bk x f in
        FCont (copy_tail_bk x f)
      else
         
        let f := fset_from f (FOut (f_out f - f_dist f)) in
        let f := copy_do3_bk x f in
        FCont (copy_tail_bk x f)
    else if Z.land op 64 =? 0 then
       
      let here := code_at s (is_distcode s) (code_val here + Z.land (f_hold f) (zmask op)) in
      dodist_bk k' x s here f
    else
       
      FBreak f BAD (Some MSG_invalid_distance_code)
  end.

 
Fixpoint dolen_bk (k : nat) (x : ffx) (s : inflate_state) (here : Z) (f : ffs) : fstep :=
  match k with
  | O => FCont f  
  | S k' =>
    let op := code_bits here in
    let f := fdrop f op in
    let op := code_op here in
    if op =? 0 then
       
      let f := fset_ob f (arr_set (f_ob f) (f_out f) (wrap8 (code_val here))) in
      FCont (fset_out f (f_out f + 1))
    else if negb (Z.land op 16 =? 0) then
       
      let f := fset_len f (code_val here) in
      let op := Z.land op 15 in
      let f := if negb (op =? 0) then
                 let f := if f_bits f <? op then fpull x f else f in
                 let f := fset_len f (wrap32 (f_len f + Z.land (wrap32 (f_hold f)) (zmask op))) in
                 fdrop f op
               else f in
      let f := fpull2_if x f in
      let here := code_at s (is_distcode s) (Z.land (f_hold f) (x_dmask x)) in
      dodist_bk 4 x s here f
    else if Z.land op 64 =? 0 then
       
      let here := code_at s (is_lencode s) (code_val here + Z.land (f_hold f) (zmask op)) in
      dolen_bk k' x s here f
    else if negb (Z.land op 32 =? 0) then
       
      FBreak f TYPE None
    else
       
      FBreak f BAD (Some MSG_invalid_literal_length_code)
  end.

 
Definition fast_trip_bk (x : ffx) (s : inflate_state) (f : ffs) : fstep :=
  let f := fpull2_if x f in
  let here := code_at s (is_lencode s) (Z.land (f_hold f) (x_lmask x)) in
  dolen_bk 4 x s here f.

 
Definition inflate_fast_bk (w : iw) : iw :=
  let s := w_s w in let c := w_c w in let r := w_r w in
   
  let in_ := ic_next_in c in
  let last := in_ + wrap32 (ic_avail_in c - 5) in
  let out := ic_next_out c in
  let beg := out - wrap32 (ir_out r - ic_avail_out c) in
  let end_ := out + wrap32 (ic_avail_out c - 257) in
  let x := mkFX (ic_input c) last beg end_ (is_wsize s) (is_whave s) (is_wnext s) (is_window s)
                (zmask (is_lenbits s)) (zmask (is_distbits s)) (is_sane s) in
  let f0 := mkF in_ out (is_hold s) (is_bits s) 0 0 0 (FOut 0) (ic_outbuf c) in
   
  let '(f, mm) :=
    iterZ (8 * ic_avail_in c + ic_avail_out c + 80)
      (fun f => match fast_trip_bk x s f with
                | FCont f' => if (f_in f' <? x_last x) && (f_out f' <? x_end x) then inl f'
                              else inr (f', None)
                | FBreak f' mode msg => inr (f', Some (mode, msg))
                end)
      (fun f => (f, None)) f0 in
   
  let len := Z.shiftr (f_bits f) 3 in
  let f := fset_in f (f_in f - len) in
  let f := fset_bits f (wrap32 (f_bits f - Z.shiftl len 3)) in
  let f := fset_hold f (Z.land (f_hold f) (zmask (f_bits f))) in
   
  let c := icset_outbuf c (f_ob f) in
  let c := icset_next_in c (f_in f) in
  let c := icset_next_out c (f_out f) in
  let c := icset_avail_in c (wrap32 (if f_in f <? x_last x then 5 + (x_last x - f_in f) else 5 - (f_in f - x_last x))) in
  let c := icset_avail_out c (wrap32 (if f_out f <? x_end x then 257 + (x_end x - f_out f) else 257 - (f_out f - x_end x))) in
  let s := iset_hold s (f_hold f) in
  let s := iset_bits s (f_bits f) in
  let '(s, c) := match mm with
                 | Some (mode, Some msg) => (iset_mode s mode, icset_msg c msg)
                 | Some (mode, None) => (iset_mode s mode, c)
                 | None => (s, c)
                 end in
  mkW s c r.

Definition back_fast (w : iw) : iw :=
  let s := w_s w in let c := w_c w in let r := w_r w in
  let s := iset_bits (iset_hold s (ir_hold r)) (ir_bits r) in
  

  let c := icset_avail_out (icset_next_out (icset_outbuf (icset_avail_in (icset_next_in c (ir_next r)) (ir_have r))
                                                         (is_window s)) (ir_put r)) (ir_left r) in
  let w' := inflate_fast_bk (mkW s c (irset_out r (is_wsize s))) in
  let s' := w_s w' in let c' := w_c w' in
  mkW (iset_window s' (ic_outbuf c')) c'
      (irset_bits (irset_hold (irset_have (irset_next (irset_left (irset_put (w_r w') (ic_next_out c')) (ic_avail_out c'))
                                                      (ic_next_in c')) (ic_avail_in c'))
                              (is_hold s')) (is_bits s')).

 
 
 
Section Hooks.
  Local Open Scope sm_scope.
  Context {St : Type}.
  Variable hooks : zhooks St.

  

  Definition inflateBackInit_m (z : zstrm) (windowBits : Z) (window_null : bool)
    : SM St (option inflate_state * zstrm * Z) :=
    if window_null || (windowBits <? 8) || (15 <? windowBits) then sret (None, z, Z_STREAM_ERROR)
    else
      let z := zs_set_msg MSG_NULL z in
      do r <- zalloc hooks 1 SIZEOF_inflate_state ;
      match r with
      | None => sret (None, z, Z_MEM_ERROR)
      | Some (b, g) =>
          let s := is_of_oracle (iv_lay ivar_ref) g b in
          let s := iset_dmax s 32768 in
          let s := iset_wbits s windowBits in
          let s := iset_wsize s (shl32 1 windowBits) in
          let s := iset_window (iset_window_blk s None) (arr_make 0 0) in
          let s := iset_wnext s 0 in
          let s := iset_whave s 0 in
          let s := iset_sane s 1 in
          sret (Some s, z, Z_OK)
      end.

   
  Definition inflateBackEnd_m (s : inflate_state) (z : zstrm) : SM St (zstrm * Z) :=
    zfree hooks (is_self_blk s) ;; sret (z, Z_OK).
End Hooks.

 
 
 
Section Back.
  Context {Ti To : Type}.
   
  Variable inf : Ti -> Ti * list Z.
   
  Variable outf : To -> list Z -> To * bool.

  Record bst : Type := mkB { b_w : iw; b_i : Ti; b_o : To }.
  Definition bset_w (b : bst) (w : iw) : bst := mkB w (b_i b) (b_o b).

   
  Inductive bres (A : Type) : Type := BOk (a : A) (b : bst) | BOut (b : bst).
  Arguments BOk {A} _ _.
  Arguments BOut {A} _.

  Definition BM (A : Type) : Type := bst -> bres A.
  Definition bret {A} (a : A) : BM A := fun b => BOk a b.
  Definition bbind {A B} (m : BM A) (k : A -> BM B) : BM B :=
    fun b => match m b with BOk a b' => k a b' | BOut b' => BOut b' end.
  Definition bseq {B} (m : BM unit) (k : BM B) : BM B := bbind m (fun _ => k).
  Definition bgets {A} (f : iw -> A) : BM A := fun b => BOk (f (b_w b)) b.
  Definition bmod (f : iw -> iw) : BM unit := fun b => BOk tt (bset_w b (f (b_w b))).
   
  Definition bleave {A} (rc : Z) : BM A := fun b => BOut (bset_w b (set_ret (b_w b) rc)).

  

  Fixpoint lift_k {A} (k : nat) (a : AM A) : BM A := fun b =>
    match a (b_w b) with
    | ARun x w' => BOk x (bset_w b w')
    | ARet rc w' => BOut (bset_w b (set_ret w' rc))
    | ALeave w' =>
        let '(i', bytes) := inf (b_i b) in
        match bytes, k with
        | [], _ | _, O => BOut (mkB (set_ret (null_in w') Z_BUF_ERROR) i' (b_o b))
        | _ :: _, S k' => lift_k k' a (mkB (refill (b_w b) bytes) i' (b_o b))
        end
    end.
  Definition lift {A} (a : AM A) : BM A := lift_k 64 a.

   
  Definition PULL : BM unit := fun b =>
    let w := b_w b in
    if ir_have (w_r w) =? 0 then
      let '(i', bytes) := inf (b_i b) in
      match bytes with
      | [] => BOut (mkB (set_ret (null_in w) Z_BUF_ERROR) i' (b_o b))
      | _ :: _ => BOk tt (mkB (refill w bytes) i' (b_o b))
      end
    else BOk tt b.

  

  Definition ROOM : BM unit := fun b =>
    let w := b_w b in
    let r := w_r w in let s := w_s w in
    if ir_left r =? 0 then
      let w1 := mkW (iset_whave s (is_wsize s)) (w_c w) (irset_left (irset_put r 0) (is_wsize s)) in
      let '(o', stop) := outf (b_o b) (arr_slice (is_window s) 0 (is_wsize s)) in
      if stop then BOut (mkB (set_ret w1 Z_BUF_ERROR) (b_i b) o')
      else BOk tt (mkB w1 (b_i b) o')
    else BOk tt b.

   
  Definition bwhile (fuel : Z) (cond : iw -> bool) (body : BM unit) : BM unit := fun b =>
    iterZ fuel
      (fun b => if cond (b_w b)
                then match body b with BOk _ b' => inl b' | BOut b' => inr (BOut b') end
                else inr (BOk tt b))
      (fun b => BOk tt b) b.

   
  Definition back_STORED : BM unit :=
    bbind (lift back_stored_am) (fun ok =>
    if ok then
      bseq (bwhile 65537 (fun w => negb (is_length (w_s w) =? 0)) (bseq PULL (bseq ROOM (bmod stored_copy))))
           (bmod (fun w => wset_s w (iset_mode (w_s w) TYPE)))
    else bret tt).

  

  Definition back_codelens : BM unit := fun b =>
    iterZ 321
      (fun b => let s := w_s (b_w b) in
                if is_have s <? is_nlen s + is_ndist s then
                  match lift codelens_body b with
                  | BOk true b' => inl b'
                  | BOk false b' => inr (BOk tt b')
                  | BOut b' => inr (BOut b')
                  end
                else inr (BOk tt b))
      (fun b => BOk tt b) b.

   
  Definition back_TABLE : BM unit :=
    bbind (lift back_table_am) (fun ok =>
    if ok then bseq back_codelens (lift back_tables_am) else bret tt).

   
  Definition back_LEN : BM unit :=
    bbind (bgets (fun w => w)) (fun w =>
    if (6 <=? ir_have (w_r w)) && (258 <=? ir_left (w_r w)) then bmod back_fast
    else
      bbind (lift back_lsym_am) (fun here =>
      let op := code_op here in
      if op =? 0 then
        bseq ROOM (bbind (bgets (fun w => is_length (w_s w))) (fun v => bmod (fun w => put_byte w v)))
      else if negb (Z.land op 32 =? 0) then bmod (fun w => wset_s w (iset_mode (w_s w) TYPE))
      else if negb (Z.land op 64 =? 0) then lift (go_bad MSG_invalid_literal_length_code)
      else
        bbind (lift (back_dist_am op)) (fun ok =>
        if ok then
          

          let trip := bseq ROOM (bmod match_copy_trip) in
          bseq trip (bwhile 259 (fun w => negb (is_length (w_s w) =? 0)) trip)
        else bret tt))).

   
  Definition back_step : BM bool :=
    bbind (bgets (fun w => is_mode (w_s w))) (fun m =>
    if m =? TYPE then bseq (lift back_type_am) (bret true)
    else if m =? STORED then bseq back_STORED (bret true)
    else if m =? TABLE then bseq back_TABLE (bret true)
    else if m =? LEN then bseq back_LEN (bret true)
    else if m =? DONE then bleave Z_STREAM_END
    else if m =? BAD then bleave Z_DATA_ERROR
    else bleave Z_STREAM_ERROR).

  

  Definition back_loop (fuel : Z) (b : bst) : bst :=
    iterZ fuel
      (fun b => match back_step b with BOk _ b' => inl b' | BOut b' => inr b' end)
      (fun b => bset_w b (set_ret (b_w b) Z_STREAM_ERROR)) b.

  

  Definition back_leave (b : bst) : bst :=
    let w := b_w b in let s := w_s w in let r := w_r w in
    if ir_left r <? is_wsize s then
      let '(o', stop) := outf (b_o b) (arr_slice (is_window s) 0 (is_wsize s - ir_left r)) in
      mkB (set_ret w (if stop && (ir_ret r =? Z_STREAM_END) then Z_BUF_ERROR else ir_ret r)) (b_i b) o'
    else b.

  Record ib_result : Type := mkIBR {
    ibr_s : inflate_state;      
    ibr_win : arr;              
    ibr_ins : Ti;                
    ibr_outs : To;               
    ibr_rc : Z                  
  }.

  

  Definition inflateBack_m (s : inflate_state) (win : arr) (in_null : bool) (bytes : list Z) (ic : Ti) (oc : To)
    (in_n : Z) : ib_result :=
    

    let self := is_self_blk s in
    let s := iset_window s win in
    let s := iset_whave (iset_last (iset_mode s TYPE) 0) 0 in
    let have := if in_null then 0 else zlength bytes in
    let c := mkIC (arr_of_list bytes) 0 have (arr_make 0 0) 0 0 0 0 0 0 MSG_NULL in
    let r := mkIR 0 have 0 (is_wsize s) 0 0 0 0 Z_OK in
    let b := back_leave (back_loop (16 * (in_n + 16)) (mkB (mkW s c r) ic oc)) in
    let w := b_w b in
    mkIBR (iset_self_blk (w_s w) self) (is_window (w_s w)) (b_i b) (b_o b) (ir_ret (w_r w)).
End Back.
