(* [comment removed for export] *)
(* THE DSL TREE'S COPY (            ,           ; base = bundle submission-19's         , which the other entry points'
   trees keep): longest_match with [chain_length] 0.  C runs [do { ... } while ((cur_match = prev[cur_match & wmask])
   > limit &&                != 0);]: the body once, and then [              ] wraps to UINT_MAX, so the walk goes on
   until [cur_match <= limit] or 2^32 trips in all.  The base gave the loop fuel [Z.to_nat chain_length] = 0, so no
   trip ran (reached in the dsl driver through deflateTune: good_length 0 and max_chain 1-3, pc-risk           ).
   CHOICE: an iteration on a BINARY counter, [lm_bin] (at most [p] trips of the same [longest_match_body], stopping
   at the first that does not continue), with [p] = 2^32 when [chain_length] is 0; a non-zero [chain_length] keeps
   the [nat] fuel [Z.to_nat chain_length].  EXACT for every state with [0 <= max_chain_length < 2^32] (a uInt):
   from a count [c] the body continues only while [wrap32 (c - 1) <> 0], so C makes at most [c] trips for [c > 0]
   and at most 2^32 for [c = 0], and both bounds are the fuel, so the fuel never cuts a walk C would make; no
   invariant on the hash chain is needed.  A 2^32 [nat] would be built by vm_compute; the binary counter costs only
   the trips made.  [lm_trips_fuel] / [lm_trips_loop] give every [longest_match_loop] lemma to the new loop; [lm_fuel]
   is the same fuel as a [nat] for statements (LmatchModel.lm_visited), never to be computed. *)

From Stdlib Require Import ZArith List Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZChecksum.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog ZIface DeflateState Trees.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Definition adler32_upd (adler : Z) (buf : list Z) : Z := adler32_model adler buf.
(* [comment removed for export] *)
Definition adler32_init : Z := 1.
(* [comment removed for export] *)
Definition crc32_upd (crc : Z) (buf : list Z) : Z := crc32_model (wrap32 crc) buf.
Definition crc32_init : Z := 0.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Inductive block_state : Set := need_more | block_done | finish_started | finish_done.

Definition block_state_eqb (a b : block_state) : bool :=
  match a, b with
  | need_more, need_more | block_done, block_done
  | finish_started, finish_started | finish_done, finish_done => true
  | _, _ => false
  end.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Definition update_hash (s : deflate_state) (h c : Z) : Z :=
  Z.land (Z.lxor (wrap32 (Z.shiftl h (ds_hash_shift s))) c) (ds_hash_mask s).

(* [comment removed for export] *)
Definition insert_string (s : deflate_state) (str : Z) : deflate_state * Z :=
  let h := update_hash s (ds_ins_h s) (arr_get (ds_window s) (str + (MIN_MATCH - 1))) in
  let s := set_ins_h s h in
  let mh := arr_get (ds_head s) h in
  let s := set_prev s (arr_set (ds_prev s) (Z.land str (ds_w_mask s)) mh) in
  let s := set_head s (arr_set (ds_head s) h (wrap16 str)) in
  (s, mh).

(* [comment removed for export] *)
Definition clear_hash (s : deflate_state) : deflate_state :=
  let s := set_head s (arr_set (ds_head s) (ds_hash_size s - 1) NIL) in
  (* zlib 1.4 (            ,           ): CLEAR_HASH also does s->slid = 0 (deflate.c l.174) *)
  set_slid (set_head s (arr_fill (ds_head s) 0 (ds_hash_size s - 1) 0)) 0.

(* [comment removed for export] *)
Fixpoint slide_hash_loop (fuel : nat) (a : arr) (n wsize : Z) : arr :=
  match fuel with
  | O => a
  | S f =>
      let p := n - 1 in
      let m := arr_get a p in
      let a := arr_set a p (wrap16 (if Z.leb wsize m then m - wsize else NIL)) in
      let n := n - 1 in
      if negb (Z.eqb n 0) then slide_hash_loop f a n wsize else a
  end.

Definition slide_hash (s : deflate_state) : deflate_state :=
  let wsize := ds_w_size s in
  let s := set_head s (slide_hash_loop (Z.to_nat (ds_hash_size s)) (ds_head s) (ds_hash_size s) wsize) in
  (* zlib 1.4 (            ,           ): slide_hash ends with s->slid = 1 (deflate.c l.209) *)
  set_slid (set_prev s (slide_hash_loop (Z.to_nat wsize) (ds_prev s) wsize wsize)) 1.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Inductive rb_dst : Set := RB_window (off : Z) | RB_next_out.

(* [comment removed for export] *)
Definition read_buf (s : deflate_state) (dst : rb_dst) (size : Z) : deflate_state * Z :=
  let st := ds_strm s in
  let len := cs_avail_in st in
  let len := if Z.ltb size len then size else len in
  if Z.eqb len 0 then (s, 0)
  else
    let st := cset_avail_in st (cs_avail_in st - len) in
    let bytes := arr_slice (cs_input st) (cs_next_in st) len in
    (* [comment removed for export] *)
    let '(s, st) :=
      match dst with
      | RB_window off => (set_window s (arr_upd (ds_window s) off bytes), st)
      | RB_next_out => (s, cs_emit st bytes)
      end in
    let st :=
      if Z.eqb (ds_wrap s) 1 then cset_adler st (adler32_upd (cs_adler st) bytes)
      else if Z.eqb (ds_wrap s) 2 then cset_adler st (crc32_upd (cs_adler st) bytes)
      else st in
    let st := cset_next_in st (cs_next_in st + len) in
    let st := cset_total_in st (wrap64 (cs_total_in st + len)) in
    (set_strm s st, len).

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Fixpoint fill_window_insert (fuel : nat) (s : deflate_state) (str : Z) : deflate_state :=
  match fuel with
  | O => s
  | S f =>
      if negb (Z.eqb (ds_insert s) 0) then
        let h := update_hash s (ds_ins_h s) (arr_get (ds_window s) (str + (MIN_MATCH - 1))) in
        let s := set_ins_h s h in
        let s := set_prev s (arr_set (ds_prev s) (Z.land str (ds_w_mask s)) (arr_get (ds_head s) h)) in
        let s := set_head s (arr_set (ds_head s) h (wrap16 str)) in
        let str := str + 1 in
        let s := set_insert s (ds_insert s - 1) in
        if Z.ltb (ds_lookahead s + ds_insert s) MIN_MATCH then s
        else fill_window_insert f s str
      else s
  end.

(* [comment removed for export] *)
Definition fill_window_body (s : deflate_state) (wsize : Z) : deflate_state * bool :=
  let more := wrap32 (ds_window_size s - ds_lookahead s - ds_strstart s) in
  (* [comment removed for export] *)
  let '(s, more) :=
    if Z.leb (wsize + (ds_w_size s - MIN_LOOKAHEAD)) (ds_strstart s) then
      (* [comment removed for export] *)
      let s := set_window s (arr_blit (ds_window s) 0 (ds_window s) wsize (wrap32 (wsize - more))) in
      let s := set_match_start s (wrap32 (ds_match_start s - wsize)) in   (* [comment removed for export] *)
      let s := set_strstart s (ds_strstart s - wsize) in
      let s := set_block_start s (ds_block_start s - wsize) in
      let s := if Z.ltb (ds_strstart s) (ds_insert s) then set_insert s (ds_strstart s) else s in
      let s := slide_hash s in
      (s, wrap32 (more + wsize))
    else (s, more) in
  if Z.eqb (cs_avail_in (ds_strm s)) 0 then (s, true)
  else
    let '(s, n) := read_buf s (RB_window (ds_strstart s + ds_lookahead s)) more in
    let s := set_lookahead s (ds_lookahead s + n) in
    let s :=
      if Z.leb MIN_MATCH (ds_lookahead s + ds_insert s) then
        let str := ds_strstart s - ds_insert s in
        let s := set_ins_h s (arr_get (ds_window s) str) in
        let s := set_ins_h s (update_hash s (ds_ins_h s) (arr_get (ds_window s) (str + 1))) in
        fill_window_insert (Z.to_nat (ds_insert s)) s str
      else s in
    (s, false).

(* [comment removed for export] *)
Fixpoint fill_window_loop (fuel : nat) (s : deflate_state) (wsize : Z) : deflate_state :=
  match fuel with
  | O => s
  | S f =>
      let '(s, brk) := fill_window_body s wsize in
      if brk then s
      else if Z.ltb (ds_lookahead s) MIN_LOOKAHEAD && negb (Z.eqb (cs_avail_in (ds_strm s)) 0)
           then fill_window_loop f s wsize
           else s
  end.

(* [comment removed for export] *)
Definition fill_window_high (s : deflate_state) : deflate_state :=
  if Z.ltb (ds_high_water s) (ds_window_size s) then
    let curr := ds_strstart s + ds_lookahead s in
    if Z.ltb (ds_high_water s) curr then
      let init := ds_window_size s - curr in
      let init := if Z.ltb WIN_INIT init then WIN_INIT else init in
      let s := set_window s (arr_fill (ds_window s) curr (wrap32 init) 0) in
      set_high_water s (curr + init)
    else if Z.ltb (ds_high_water s) (curr + WIN_INIT) then
      let init := curr + WIN_INIT - ds_high_water s in
      let init := if Z.ltb (ds_window_size s - ds_high_water s) init
                  then ds_window_size s - ds_high_water s else init in
      let s := set_window s (arr_fill (ds_window s) (ds_high_water s) (wrap32 init) 0) in
      set_high_water s (ds_high_water s + init)
    else s
  else s.

Definition fill_window (s : deflate_state) : deflate_state :=
  let wsize := ds_w_size s in
  let s := fill_window_loop 263%nat s wsize in
  fill_window_high s.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Definition configuration_table (level : Z) : Z * Z * Z * Z :=
  match level with
  | 0 => (0, 0, 0, 0)         (* [comment removed for export] *)
  | 1 => (4, 4, 8, 4)         (* [comment removed for export] *)
  | 2 => (4, 5, 16, 8)
  | 3 => (4, 6, 32, 32)
  | 4 => (4, 4, 16, 16)       (* [comment removed for export] *)
  | 5 => (8, 16, 32, 32)
  | 6 => (8, 16, 128, 128)
  | 7 => (8, 32, 128, 256)
  | 8 => (32, 128, 258, 1024)
  | _ => (32, 258, 258, 4096) (* [comment removed for export] *)
  end.

Definition lm_init (s : deflate_state) : deflate_state :=
  let s := set_window_size s (2 * ds_w_size s) in
  let s := clear_hash s in
  let '(good, lazy, nice, chain) := configuration_table (ds_level s) in
  let s := set_max_lazy_match s lazy in
  let s := set_good_match s good in
  let s := set_nice_match s nice in
  let s := set_max_chain_length s chain in
  let s := set_strstart s 0 in
  let s := set_block_start s 0 in
  let s := set_lookahead s 0 in
  let s := set_insert s 0 in
  let s := set_prev_length s (MIN_MATCH - 1) in
  let s := set_match_length s (MIN_MATCH - 1) in
  let s := set_match_available s 0 in
  set_ins_h s 0.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Fixpoint lm_cmpk (k : nat) (w : arr) (scan mtch : Z) : Z * Z * bool :=
  match k with
  | O => (scan, mtch, true)
  | S k' =>
      let scan := scan + 1 in
      let mtch := mtch + 1 in
      if Z.eqb (arr_get w scan) (arr_get w mtch) then lm_cmpk k' w scan mtch
      else (scan, mtch, false)
  end.

(* [comment removed for export] *)
Fixpoint lm_cmp_loop (fuel : nat) (w : arr) (scan mtch strend : Z) : Z :=
  match fuel with
  | O => scan
  | S f =>
      let '(scan, mtch, ok) := lm_cmpk 8%nat w scan mtch in
      if ok && Z.ltb scan strend then lm_cmp_loop f w scan mtch strend else scan
  end.

(* [comment removed for export] *)
Definition longest_match_body (s : deflate_state)
  (cur_match chain_length best_len nice_match limit scan_end1 scan_end : Z)
  : deflate_state * Z * Z * Z * Z * Z * bool :=
  let w := ds_window s in
  let scan := ds_strstart s in
  let mtch := cur_match in
  let '(s, best_len, scan_end1, scan_end, brk) :=
    if negb (Z.eqb (arr_get w (mtch + best_len)) scan_end)
       || negb (Z.eqb (arr_get w (mtch + best_len - 1)) scan_end1)
       || negb (Z.eqb (arr_get w mtch) (arr_get w scan))
       || negb (Z.eqb (arr_get w (mtch + 1)) (arr_get w (scan + 1)))
    then (s, best_len, scan_end1, scan_end, false)          (* [comment removed for export] *)
    else
      (* [comment removed for export] *)
      let strend := scan + MAX_MATCH in
      let scan' := lm_cmp_loop 33%nat w (scan + 2) (mtch + 2) strend in
      let len := MAX_MATCH - (strend - scan') in
      if Z.ltb best_len len then
        let s := set_match_start s cur_match in
        let best_len := len in
        if Z.leb nice_match len then (s, best_len, scan_end1, scan_end, true)   (* [comment removed for export] *)
        else (s, best_len, arr_get w (scan + best_len - 1), arr_get w (scan + best_len), false)
      else (s, best_len, scan_end1, scan_end, false) in
  if brk then (s, best_len, scan_end1, scan_end, cur_match, chain_length, false)
  else
    (* [comment removed for export] *)
    let cur_match := arr_get (ds_prev s) (Z.land cur_match (ds_w_mask s)) in
    if Z.ltb limit cur_match then
      let chain_length := wrap32 (chain_length - 1) in
      if negb (Z.eqb chain_length 0)
      then (s, best_len, scan_end1, scan_end, cur_match, chain_length, true)
      else (s, best_len, scan_end1, scan_end, cur_match, chain_length, false)
    else (s, best_len, scan_end1, scan_end, cur_match, chain_length, false).

(* [comment removed for export] *)
Fixpoint longest_match_loop (fuel : nat) (s : deflate_state)
  (cur_match chain_length best_len nice_match limit scan_end1 scan_end : Z)
  : deflate_state * Z :=
  match fuel with
  | O => (s, best_len)
  | S f =>
      let '(s, best_len, scan_end1, scan_end, cur_match, chain_length, cont) :=
        longest_match_body s cur_match chain_length best_len nice_match limit scan_end1 scan_end in
      if cont then longest_match_loop f s cur_match chain_length best_len nice_match limit scan_end1 scan_end
      else (s, best_len)
  end.

(** the same trips on a binary counter (the header's CHOICE): [lm_bin p] makes at most [p] trips of
    [longest_match_body] over the loop variables [(s, cur_match, chain_length, best_len, scan_end1, scan_end)],
    stopping at the first trip that does not continue; the flag says whether the last trip made would continue *)
Definition lm_vars : Type := (deflate_state * Z * Z * Z * Z * Z)%type.
Definition lm_step (nice_match limit : Z) (x : lm_vars) : lm_vars * bool :=
  let '(s, cur_match, chain_length, best_len, scan_end1, scan_end) := x in
  let '(s, best_len, scan_end1, scan_end, cur_match, chain_length, cont) :=
    longest_match_body s cur_match chain_length best_len nice_match limit scan_end1 scan_end in
  ((s, cur_match, chain_length, best_len, scan_end1, scan_end), cont).
Fixpoint lm_bin (p : positive) (nice_match limit : Z) (x : lm_vars) : lm_vars * bool :=
  match p with
  | xH => lm_step nice_match limit x
  | xO q =>
      let '(y, c) := lm_bin q nice_match limit x in
      if c then lm_bin q nice_match limit y else (y, false)
  | xI q =>
      let '(y, c) := lm_step nice_match limit x in
      if c then (let '(z, c2) := lm_bin q nice_match limit y in if c2 then lm_bin q nice_match limit z else (z, false))
      else (y, false)
  end.
Definition lm_proj (x : lm_vars) : deflate_state * Z :=
  let '(s, _, _, best_len, _, _) := x in (s, best_len).

(** the walk from a count [chain_length0]: 2^32 trips at most when it is 0 (the wrap), else [chain_length0] *)
Definition lm_trips (chain_length0 : Z) (s : deflate_state)
  (cur_match chain_length best_len nice_match limit scan_end1 scan_end : Z) : deflate_state * Z :=
  if chain_length0 =? 0 then
    let '(y, _) := lm_bin 4294967296 nice_match limit (s, cur_match, chain_length, best_len, scan_end1, scan_end) in
    lm_proj y
  else longest_match_loop (Z.to_nat chain_length0) s cur_match chain_length best_len nice_match limit scan_end1 scan_end.

(** ... is a [longest_match_loop] for some fuel, so every [forall fuel] lemma about the loop covers it *)
Fixpoint lm_nat (n : nat) (nice_match limit : Z) (x : lm_vars) : lm_vars * bool :=
  match n with
  | O => (x, true)
  | S m => let '(y, c) := lm_step nice_match limit x in if c then lm_nat m nice_match limit y else (y, false)
  end.
Lemma lm_nat_add : forall a b nice_match limit x,
  lm_nat (a + b) nice_match limit x = let '(y, c) := lm_nat a nice_match limit x in if c then lm_nat b nice_match limit y else (y, false).
Proof.
  induction a as [|a IH]; intros b nice_match limit x; [reflexivity|].
  cbn [lm_nat Nat.add]. destruct (lm_step nice_match limit x) as [y c]. destruct c; [apply IH| reflexivity].
Qed.
Lemma lm_bin_nat : forall p nice_match limit x, lm_bin p nice_match limit x = lm_nat (Pos.to_nat p) nice_match limit x.
Proof.
  induction p as [q IH|q IH|]; intros nice_match limit x.
  - rewrite Pos2Nat.inj_xI. cbn [lm_bin lm_nat Nat.mul]. rewrite Nat.add_0_r.
    destruct (lm_step nice_match limit x) as [y c]. destruct c; [| reflexivity].
    rewrite lm_nat_add, IH. destruct (lm_nat (Pos.to_nat q) nice_match limit y) as [z c2]. destruct c2; [apply IH| reflexivity].
  - rewrite Pos2Nat.inj_xO. cbn [lm_bin Nat.mul]. rewrite Nat.add_0_r, lm_nat_add, IH.
    destruct (lm_nat (Pos.to_nat q) nice_match limit x) as [y c]. destruct c; [apply IH| reflexivity].
  - cbn [lm_bin]. change (Pos.to_nat 1) with 1%nat. cbn [lm_nat].
    destruct (lm_step nice_match limit x) as [y c]. destruct c; reflexivity.
Qed.
Lemma loop_lm_nat : forall n s cur_match chain_length best_len nice_match limit scan_end1 scan_end,
  longest_match_loop n s cur_match chain_length best_len nice_match limit scan_end1 scan_end
  = lm_proj (fst (lm_nat n nice_match limit (s, cur_match, chain_length, best_len, scan_end1, scan_end))).
Proof.
  induction n as [|n IH]; intros; [reflexivity|]. cbn [longest_match_loop lm_nat lm_step].
  destruct (longest_match_body s cur_match chain_length best_len nice_match limit scan_end1 scan_end)
    as [[[[[[s1 b1] e1] e2] c1] l1] cont].
  destruct cont; [apply IH| reflexivity].
Qed.
(** the walk's fuel as a [nat], for statements only (LmatchModel.lm_visited): never compute it at 0 *)
Definition lm_fuel (chain_length0 : Z) : nat :=
  if chain_length0 =? 0 then Pos.to_nat 4294967296 else Z.to_nat chain_length0.
Lemma lm_trips_fuel : forall c0 s cur_match chain_length best_len nice_match limit scan_end1 scan_end,
  lm_trips c0 s cur_match chain_length best_len nice_match limit scan_end1 scan_end
  = longest_match_loop (lm_fuel c0) s cur_match chain_length best_len nice_match limit scan_end1 scan_end.
Proof.
  intros. unfold lm_trips, lm_fuel. destruct (c0 =? 0); [| reflexivity].
  rewrite loop_lm_nat, lm_bin_nat.
  destruct (lm_nat (Pos.to_nat 4294967296) nice_match limit (s, cur_match, chain_length, best_len, scan_end1, scan_end)). reflexivity.
Qed.
Lemma lm_trips_loop : forall c0 s cur_match chain_length best_len nice_match limit scan_end1 scan_end,
  exists fuel, lm_trips c0 s cur_match chain_length best_len nice_match limit scan_end1 scan_end
               = longest_match_loop fuel s cur_match chain_length best_len nice_match limit scan_end1 scan_end.
Proof. intros. eexists. apply lm_trips_fuel. Qed.

(* [comment removed for export] *)
Definition longest_match (s : deflate_state) (cur_match : Z) : deflate_state * Z :=
  let chain_length := ds_max_chain_length s in
  let scan := ds_strstart s in
  let best_len := ds_prev_length s in                    (* [comment removed for export] *)
  let nice_match := ds_nice_match s in
  let max_dist := ds_w_size s - MIN_LOOKAHEAD in         (* [comment removed for export] *)
  let limit := if Z.ltb max_dist (ds_strstart s) then ds_strstart s - max_dist else NIL in
  let w := ds_window s in
  let scan_end1 := arr_get w (scan + best_len - 1) in
  let scan_end := arr_get w (scan + best_len) in
  let chain_length := if Z.leb (ds_good_match s) (ds_prev_length s)
                      then Z.shiftr chain_length 2 else chain_length in
  let nice_match := if Z.ltb (ds_lookahead s) nice_match  (* [comment removed for export] *)
                    then ds_lookahead s else nice_match in
  let '(s, best_len) :=
    lm_trips chain_length s cur_match chain_length best_len
             nice_match limit scan_end1 scan_end in
  if Z.leb best_len (ds_lookahead s) then (s, best_len) else (s, ds_lookahead s).

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Definition putShortMSB (s : deflate_state) (b : Z) : deflate_state :=
  let s := put_byte s (Z.shiftr b 8) in
  put_byte s (Z.land b 255).

(* [comment removed for export] *)
Definition flush_pending (s : deflate_state) : deflate_state :=
  let s := tr_flush_bits s in
  let len := wrap32 (ds_pending s) in
  let st := ds_strm s in
  let len := if Z.ltb (cs_avail_out st) len then cs_avail_out st else len in
  if Z.eqb len 0 then s
  else
    let st := cs_emit st (arr_slice (ds_pending_buf s) (ds_pending_out s) len) in
    let s := set_pending_out s (ds_pending_out s + len) in
    let st := cset_total_out st (wrap64 (cs_total_out st + len)) in
    let st := cset_avail_out st (cs_avail_out st - len) in
    let s := set_strm s st in
    let s := set_pending s (ds_pending s - len) in
    if Z.eqb (ds_pending s) 0 then set_pending_out s 0 else s.

(* [comment removed for export] *)
Definition flush_block_only (s : deflate_state) (last : Z) : deflate_state :=
  let buf := if Z.leb 0 (ds_block_start s) then Some (wrap32 (ds_block_start s)) else None in
  let stored_len := wrap64 (ds_strstart s - ds_block_start s) in
  let s := tr_flush_block s buf stored_len last in
  let s := set_block_start s (ds_strstart s) in
  flush_pending s.
