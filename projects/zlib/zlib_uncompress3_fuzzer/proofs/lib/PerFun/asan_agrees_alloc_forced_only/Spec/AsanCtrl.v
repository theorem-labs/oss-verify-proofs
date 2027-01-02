(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: one copy each of qprim_ids (from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/ARepQ.v), ndist (from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/ARep.v), is_sec (from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/AHeapP.v) and enq_is_app (from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/AFreeRead.v) moved here; the other
   copies are deleted. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/AsanCtrl.v, SHA-256
   f7bec4183a80eb049e5ae18cf346b6c5528286cc3b1fc4dfb5bc3ed1e454fe1c; only the target's name and the library's path. *)
(* Modified by Theorem Labs, 2026-12: lemmas, definitions and tactics that nothing uses left out. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/AsanCtrl.v, SHA-256
   37446ba81550c6158b88fde38d9ba83508256fe65e4e93e51956b391fff11b48; with the module paths of this target. *)

From Stdlib Require Import ZArith NArith List Bool.
From stdpp Require Import gmap.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require Import STree.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.

Local Open Scope Z_scope.
Local Open Scope stree_scope.


Inductive aundef :=
| UBadAnswer
| UBadPtr
| USpin
| UCheck (tag : Z)
| UUnmodeled.

Inductive aev : Type :=
| ASetTid (addr : Z)
| ABrk (addr : Z)
| AMmap (addr len prot flags : Z)
| AMunmap (addr len : Z)
| AMprotect (addr len prot : Z)
| AUndef (why : aundef).

Definition AM (R : Type) := stree aev Z R.
Definition aret {R} (r : R) : AM R := SRet r.
Definition aundef_ {R} (w : aundef) (k : AM R) : AM R := SVis (AUndef w) (fun _ => k).

Definition PROT_NONE : Z := 0.
Definition PROT_RW : Z := 3.
Definition F_ANON : Z := 34.
Definition F_FIXED : Z := 50.
Definition F_NORES : Z := 16418.
Definition F_FIXNORES : Z := 16434.
Definition PG : Z := 4096.
Definition TWO64 : Z := 2^64.
Definition ENOSYS : Z := 38.
Definition ALLOC_TOP_MIN : Z := 0x7fff7f800000.
Definition STACK_MAX : Z := 2^23.
Definition atop_of_sp (sp0 : Z) : Z := sp0 - STACK_MAX.

Definition is_err (r : Z) : bool := (TWO64 - 4096 <? r).
Definition rup (x a : Z) : Z := ((x + a - 1) / a) * a.
Definition rdn (x a : Z) : Z := (x / a) * a.

Definition mmap_answer_ok (atop len r : Z) : bool :=
  is_err r || ((0 <? r) && (r mod PG =? 0) && (r + rup len PG <=? atop) && (r <? TWO64)).
Definition fixed_answer_ok (a r : Z) : bool := is_err r || (r =? a).
Definition brk0_answer_ok (r : Z) : bool := (0 <? r) && (r <? TWO64).


Definition K_SPACE_SIZE : Z := 2^37.
Definition K_SPACE_EXTRA : Z := 0x1000.
Definition K_REGION : Z := 2^32.
Definition K_FREEARR_OFF : Z := 0xE0000000.
Definition K_FREEARR_MAX : Z := 0x20000000.
Definition K_USER_MAP : Z := 0x40000.
Definition K_FREEARR_MAP : Z := 0x40000.
Definition UWIN : Z := 0x40000000.
Definition K_NUM_CLASSES : Z := 32.
Definition K_BATCH_CLASS : Z := 24.
Definition K_PTRARR_RESERVE : Z := 0x800000.
Definition K_PTRARR_COMMIT : Z := 0x20000.
Definition K_CHUNKS_BLOCK : Z := 16384.
Definition Q_MAX : Z := 0x10000000.
Definition Q_MIN : Z := 241591905.
Definition Q_CACHE : Z := 0x100000.
Definition Q_BATCH : Z := 1021.
Definition Q_BATCH_BYTES : Z := 8192.
Definition FAKESTACK_BYTES : Z := 0xb09000.
Definition STACK_SIZE : Z := 0x800000.
Definition LOW_SHADOW_ADDR : Z := 0x7fff7000.
Definition LOW_SHADOW_LEN : Z := 0x10000000.
Definition HIGH_SHADOW_ADDR : Z := 0x2008fff7000.
Definition HIGH_SHADOW_LEN : Z := 0xdfff0001000.
Definition GAP_ADDR : Z := 0x8fff7000.
Definition GAP_LEN : Z := 0x20000000000.

Definition size_of_class (c : Z) : Z :=
  if c <=? 16 then 32 * c
  else if c =? 31 then 64
  else let t := Z.shiftl 512 (Z.shiftr (c - 16) 1) in
       if Z.odd (c - 16) then t + Z.shiftr t 1 else t.

Definition class_id (s : Z) : Z :=
  if s <=? 512 then Z.shiftr (s + 31) 5
  else let l := Z.log2 s in
       let hbits := Z.land (Z.shiftr s (l - 1)) 1 in
       let lbits := Z.land s (Z.shiftl 1 (l - 1) - 1) in
       16 + Z.shiftl (l - 9) 1 + hbits + (if lbits =? 0 then 0 else 1).

Definition max_cached (c : Z) : Z := 2 * Z.max 1 (Z.min 8 (1024 / size_of_class c)).

Definition rz_log (n : Z) : Z :=
  if n <=? 48 then 0 else if n <=? 96 then 1 else if n <=? 448 then 2 else if n <=? 3968 then 3
  else if n <=? 16128 then 4 else if n <=? 32256 then 5 else if n <=? 64512 then 6 else 7.
Definition rz_size (n : Z) : Z := Z.shiftl 16 (rz_log n).

Definition rounded_size (n : Z) : Z := rup (Z.max n 8) 8.
Definition needed0 (n : Z) : Z := rounded_size n + rz_size n.


Record aclass := mkAClass {
  c_mapped_user : Z;
  c_allocated_user : Z;
  c_num_freed : Z;
  c_mapped_free_array : Z;
  c_count : Z
}.
Definition aclass0 : aclass := mkAClass 0 0 0 0 0.

Inductive achunk :=
| CPrim (c : Z) (n : Z)
| CSec (map_beg map_size : Z) (n : Z).
Definition chunk_size (ch : achunk) : Z := match ch with CPrim _ n => n | CSec _ _ n => n end.

Record abatch := mkABatch { b_count : Z; b_size : Z; b_chunks : list achunk }.

Definition aptr : Type := N.

Record astate := mkAState {
  a_space_beg : Z;
  a_ptr_array : Z;
  a_nres : Z;
  a_nsec : Z;
  a_cinit : bool;
  a_cls : gmap Z aclass;
  a_live : gmap N achunk;
  a_next : N;
  a_qloc : list abatch;
  a_qloc_bytes : Z;
  a_qglob : list abatch;
  a_qglob_bytes : Z
}.

Definition ainit (space_beg ptr_array : Z) : astate :=
  mkAState space_beg ptr_array 0 0 false ∅ ∅ 0%N [] 0 [] 0.

Definition set_nres v st := mkAState (a_space_beg st) (a_ptr_array st) v (a_nsec st) (a_cinit st) (a_cls st) (a_live st) (a_next st) (a_qloc st) (a_qloc_bytes st) (a_qglob st) (a_qglob_bytes st).
Definition set_nsec v st := mkAState (a_space_beg st) (a_ptr_array st) (a_nres st) v (a_cinit st) (a_cls st) (a_live st) (a_next st) (a_qloc st) (a_qloc_bytes st) (a_qglob st) (a_qglob_bytes st).
Definition set_cinit v st := mkAState (a_space_beg st) (a_ptr_array st) (a_nres st) (a_nsec st) v (a_cls st) (a_live st) (a_next st) (a_qloc st) (a_qloc_bytes st) (a_qglob st) (a_qglob_bytes st).
Definition set_cls v st := mkAState (a_space_beg st) (a_ptr_array st) (a_nres st) (a_nsec st) (a_cinit st) v (a_live st) (a_next st) (a_qloc st) (a_qloc_bytes st) (a_qglob st) (a_qglob_bytes st).
Definition set_live v st := mkAState (a_space_beg st) (a_ptr_array st) (a_nres st) (a_nsec st) (a_cinit st) (a_cls st) v (a_next st) (a_qloc st) (a_qloc_bytes st) (a_qglob st) (a_qglob_bytes st).
Definition set_next v st := mkAState (a_space_beg st) (a_ptr_array st) (a_nres st) (a_nsec st) (a_cinit st) (a_cls st) (a_live st) v (a_qloc st) (a_qloc_bytes st) (a_qglob st) (a_qglob_bytes st).
Definition set_qloc l b st := mkAState (a_space_beg st) (a_ptr_array st) (a_nres st) (a_nsec st) (a_cinit st) (a_cls st) (a_live st) (a_next st) l b (a_qglob st) (a_qglob_bytes st).
Definition set_qglob l b st := mkAState (a_space_beg st) (a_ptr_array st) (a_nres st) (a_nsec st) (a_cinit st) (a_cls st) (a_live st) (a_next st) (a_qloc st) (a_qloc_bytes st) l b.

Definition get_cls (st : astate) (c : Z) : aclass := default aclass0 ((a_cls st) !! c).
Definition put_cls (c : Z) (r : aclass) (st : astate) : astate := set_cls (<[c := r]> (a_cls st)) st.
Definition cls_set_count v r := mkAClass (c_mapped_user r) (c_allocated_user r) (c_num_freed r) (c_mapped_free_array r) v.
Definition cls_set_num_freed v r := mkAClass (c_mapped_user r) (c_allocated_user r) v (c_mapped_free_array r) (c_count r).
Definition cls_set_mapped_free_array v r := mkAClass (c_mapped_user r) (c_allocated_user r) (c_num_freed r) v (c_count r).
Definition cls_set_mapped_user v r := mkAClass v (c_allocated_user r) (c_num_freed r) (c_mapped_free_array r) (c_count r).
Definition cls_set_allocated_user v r := mkAClass (c_mapped_user r) v (c_num_freed r) (c_mapped_free_array r) (c_count r).

Definition max_count (st : astate) (c : Z) : Z := if a_cinit st then max_cached c else 0.
Definition region_beg (st : astate) (c : Z) : Z := a_space_beg st + c * K_REGION.

Definition chunk_user_beg (ch : achunk) : Z := match ch with CSec mb _ n => mb + PG + rz_size n | CPrim _ _ => 0 end.
Definition aptr_addr (st : astate) (p : aptr) : Z :=
  match (a_live st) !! p with Some ch => chunk_user_beg ch | None => 0 end.

Definition poison0 {R} (addr size : Z) (k : AM R) : AM R := k.


Definition ev {R} (e : aev) (k : Z -> AM R) : AM R := SVis e k.

Definition must_map {R} (atop len prot flags : Z) (k : Z -> AM R) : AM R :=
  ev (AMmap 0 len prot flags) (fun r =>
    if negb (mmap_answer_ok atop len r) then aundef_ UBadAnswer (k 0)
    else if is_err r then aundef_ USpin (k 0) else k r).
Definition must_map_fixed {R} (addr len prot flags : Z) (k : AM R) : AM R :=
  ev (AMmap addr len prot flags) (fun r =>
    if negb (fixed_answer_ok addr r) then aundef_ UBadAnswer k
    else if is_err r then aundef_ USpin k else k).

Definition musl_startup_malloc {R} (atop : Z) (k : AM R) : AM R :=
  ev (ABrk 0) (fun b0 =>
    if negb (brk0_answer_ok b0) then aundef_ UBadAnswer k else
    let cur := rup b0 PG in
    let new := cur + 2 * PG in
    ev (ABrk new) (fun r =>
      let group := ev (AMmap 0 PG PROT_RW F_ANON) (fun _ => k) in
      if r =? new then
        ev (AMmap cur PG PROT_NONE F_FIXED) (fun _ => group)
      else if r =? b0 then
        ev (AMmap 0 (2 * PG) PROT_NONE F_ANON) (fun p =>
          if negb (mmap_answer_ok atop (2 * PG) p) then aundef_ UBadAnswer k
          else if is_err p then k
          else ev (AMprotect (p + PG) PG PROT_RW) (fun r2 =>
                 if (r2 =? 0) || (r2 =? TWO64 - ENOSYS) then group else k))
      else aundef_ UBadAnswer k)).


Definition ensure_free_array {R} (st : astate) (c num_freed : Z) (k : astate -> bool -> AM R) : AM R :=
  let r := get_cls st c in
  let needed := num_freed * 4 in
  if needed <=? c_mapped_free_array r then k st true else
  let new_mapped := rup needed K_FREEARR_MAP in
  if K_FREEARR_MAX <? new_mapped then aundef_ (UCheck 751) (k st false) else
  let cur_end := region_beg st c + K_FREEARR_OFF + c_mapped_free_array r in
  ev (AMmap cur_end (new_mapped - c_mapped_free_array r) PROT_RW F_FIXED) (fun a =>
    if negb (fixed_answer_ok cur_end a) then aundef_ UBadAnswer (k st false)
    else if is_err a then k st false
    else k (put_cls c (cls_set_mapped_free_array new_mapped r) st) true).

Definition populate_free_array {R} (st : astate) (c requested : Z) (k : astate -> bool -> AM R) : AM R :=
  let size := size_of_class c in
  let r := get_cls st c in
  let total_user := c_allocated_user r + requested * size in
  let after_map (st1 : astate) : AM R :=
    let r1 := get_cls st1 c in
    let new_cnt := (c_mapped_user r1 - c_allocated_user r1) / size in
    let total_freed := c_num_freed r1 + new_cnt in
    ensure_free_array st1 c total_freed (fun st2 ok =>
      if negb ok then k st2 false else
      let r2 := get_cls st2 c in
      k (put_cls c (cls_set_allocated_user (c_allocated_user r2 + new_cnt * size) (cls_set_num_freed total_freed r2)) st2) true) in
  if total_user <=? c_mapped_user r then after_map st else
  let ums := rup (total_user - c_mapped_user r) K_USER_MAP in
  if K_FREEARR_OFF <? c_mapped_user r + ums then aundef_ (UCheck 705) (k st false)
  else if UWIN <? c_mapped_user r + ums + 64 then aundef_ (UCheck 706) (k st false)
  else
  let beg := region_beg st c + c_mapped_user r in
  ev (AMmap beg ums PROT_RW F_FIXED) (fun a =>
    if negb (fixed_answer_ok beg a) then aundef_ UBadAnswer (k st false)
    else if is_err a then k st false
    else after_map (put_cls c (cls_set_mapped_user (c_mapped_user r + ums) r) st)).

Definition init_cache (st : astate) : astate := if a_cinit st then st else set_cinit true st.

Definition cache_alloc {R} (st : astate) (c : Z) (k : astate -> bool -> AM R) : AM R :=
  let r := get_cls st c in
  if 0 <? c_count r then k (put_cls c (cls_set_count (c_count r - 1) r) st) true else
  let st1 := init_cache st in
  let n := max_count st1 c / 2 in
  let r1 := get_cls st1 c in
  let take (st2 : astate) : AM R :=
    let r2 := get_cls st2 c in
    if c_num_freed r2 <? n then aundef_ (UCheck 229) (k st2 false)
    else k (put_cls c (cls_set_count (n - 1) (cls_set_num_freed (c_num_freed r2 - n) r2)) st2) true in
  if n <=? c_num_freed r1 then take st1
  else populate_free_array st1 c (n - c_num_freed r1) (fun st2 ok => if ok then take st2 else k st2 false).


Definition K_HIGH_MEM : Z := 0x10007fff8000.
Definition iv_clear (a n : Z) (iv : Z * Z) : bool := (a + n <=? fst iv) || (snd iv <=? a).
Definition avoids_all (a n : Z) (l : list (Z * Z)) : bool := forallb (iv_clear a n) l.

Definition sec_iv (ch : achunk) : list (Z * Z) :=
  match ch with CSec mb ms _ => [(mb, mb + ms)] | CPrim _ _ => [] end.
Definition achunks (st : astate) : list achunk :=
  map snd (map_to_list (a_live st)) ++ flat_map b_chunks (a_qloc st ++ a_qglob st).
Definition asec_ranges (st : astate) : list (Z * Z) := flat_map sec_iv (achunks st).

Definition drain {R} (st : astate) (k : astate -> AM R) : AM R :=
  let st1 := set_qglob (a_qglob st ++ a_qloc st) (a_qglob_bytes st + a_qloc_bytes st) (set_qloc [] 0 st) in
  if Q_MAX <? a_qglob_bytes st1 then aundef_ (UCheck 2560) (k st1) else k st1.

Definition enqueue {R} (st : astate) (ch : achunk) (k : astate -> AM R) : AM R :=
  let n := chunk_size ch in
  let new_batch (st0 : astate) : AM R :=
    cache_alloc st0 K_BATCH_CLASS (fun st1 ok =>
      if negb ok then aundef_ USpin (k st1)
      else k (set_qloc (a_qloc st1 ++ [mkABatch 1 (n + Q_BATCH_BYTES) [ch]]) (a_qloc_bytes st1 + n + Q_BATCH_BYTES) st1)) in
  match rev (a_qloc st) with
  | [] => new_batch st
  | b :: rl =>
      if b_count b =? Q_BATCH then new_batch st
      else k (set_qloc (rev (mkABatch (b_count b + 1) (b_size b + n) (ch :: b_chunks b) :: rl)) (a_qloc_bytes st + n) st)
  end.

Definition afree (st : astate) (p : option aptr) : AM astate :=
  match p with
  | None => aret st
  | Some id =>
    match (a_live st) !! id with
    | None => aundef_ UBadPtr (aret st)
    | Some ch =>
      let st1 := set_live (delete id (a_live st)) st in
      let after (st2 : astate) : AM astate :=
        if Q_CACHE <? a_qloc_bytes st2 then drain st2 (fun st3 => aret st3) else aret st2 in
      if chunk_size ch <=? Q_MAX then enqueue st1 ch after
      else aundef_ (UCheck 2561) (after st1)
    end
  end.

Definition aannotate (st : astate) (p : aptr) (cap old new : Z) : AM astate :=
  match (a_live st) !! p with
  | None => aundef_ UBadPtr (aret st)
  | Some ch =>
    if negb ((0 <=? old) && (old <=? cap) && (0 <=? new) && (new <=? cap)) then aundef_ UBadPtr (aret st)
    else if 2^40 <? cap then aundef_ (UCheck 438) (aret st)
    else if old =? new then aret st
    else if negb (Z.land cap 7 =? 0) && (rdn cap 8 <? Z.min old new) then aundef_ UUnmodeled (aret st)
    else if old <? new then
      match ch with
      | CPrim _ _ => aret st
      | CSec _ _ _ => let beg := chunk_user_beg ch in
                      let a := rdn old 8 in let b1 := rdn new 8 in
                      if a <? b1 then poison0 (beg + a) (b1 - a) (aret st) else aret st
      end
    else aret st
  end.

Definition batches_bytes (l : list abatch) : Z := fold_right (fun b acc => b_size b + acc) 0 l.


Definition qprim_ids (es : list (achunk * Z)) : list (Z * Z) :=
  flat_map (fun e => match fst e with CPrim c _ => [(c, snd e)] | CSec _ _ _ => [] end) es.

Definition ndist (st : astate) (c : Z) : Z := c_allocated_user (get_cls st c) / size_of_class c.

Definition is_sec (ch : achunk) : bool := match ch with CSec _ _ _ => true | CPrim _ _ => false end.

Definition enq_is_app (st : astate) : bool :=
  match rev (a_qloc st) with b :: _ => negb (b_count b =? Q_BATCH) | [] => false end.
