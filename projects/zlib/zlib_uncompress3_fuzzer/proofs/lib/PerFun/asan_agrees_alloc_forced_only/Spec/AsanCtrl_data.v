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
   f7bec4183a80eb049e5ae18cf346b6c5528286cc3b1fc4dfb5bc3ed1e454fe1c; the items that hold data of
   asan_agrees_alloc_forced_only/Spec/AsanCtrl.v; comments added or reworded. *)
(* Modified by Theorem Labs, 2026-12: lemmas, definitions and tactics that nothing uses left out. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/AsanCtrl_data.v, SHA-256
   b96beddf0d25460c179a2269044f942034af3d1a9481e74fe69df14c8e25b39f; with the module paths of this target. *)
(* 2 modules: data of the program that stood in AsanCtrl (AsanCtrl, AsanCtrl_2). *)
From Stdlib Require ZArith.ZArith NArith.NArith Lists.List Bool.Bool.
From stdpp Require gmap.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require STree AsanCtrl.

Module AsanCtrl.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.Bool.Bool stdpp.gmap.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope Z_scope.
Local Open Scope stree_scope.
Definition K_ALIGN : Z := 0x10000.
Definition K_MAX_SIZE : Z := 0x10000.
Definition is_primary (n : Z) : bool := AsanCtrl.needed0 n <=? K_MAX_SIZE.
Definition needed_size (n : Z) : Z := if is_primary n then AsanCtrl.needed0 n else AsanCtrl.needed0 n + AsanCtrl.rz_size
  n.
Definition sec_map_size (n : Z) : Z := AsanCtrl.rup (needed_size n) AsanCtrl.PG + AsanCtrl.PG.
Definition astartup (tid_addr sp0 : Z) : AsanCtrl.AM AsanCtrl.astate :=
  let must_map {R} := @AsanCtrl.must_map R (AsanCtrl.atop_of_sp sp0) in
  AsanCtrl.ev (AsanCtrl.ASetTid tid_addr) (fun _ =>
  must_map 0x10000 AsanCtrl.PROT_RW AsanCtrl.F_ANON (fun _ =>
  must_map 0x38e000 AsanCtrl.PROT_RW AsanCtrl.F_ANON (fun _ =>
  AsanCtrl.must_map_fixed AsanCtrl.LOW_SHADOW_ADDR AsanCtrl.LOW_SHADOW_LEN AsanCtrl.PROT_RW AsanCtrl.F_FIXNORES (
  AsanCtrl.must_map_fixed AsanCtrl.HIGH_SHADOW_ADDR AsanCtrl.HIGH_SHADOW_LEN AsanCtrl.PROT_RW AsanCtrl.F_FIXNORES (
  AsanCtrl.must_map_fixed AsanCtrl.GAP_ADDR AsanCtrl.GAP_LEN AsanCtrl.PROT_NONE AsanCtrl.F_FIXNORES (
  must_map (AsanCtrl.K_SPACE_SIZE + AsanCtrl.K_SPACE_EXTRA + K_ALIGN) AsanCtrl.PROT_NONE AsanCtrl.F_NORES (fun b6 =>
  let space_beg := b6 + K_ALIGN - Z.land b6 (K_ALIGN - 1) in
  AsanCtrl.must_map_fixed (space_beg + AsanCtrl.K_SPACE_SIZE) 0x1000 AsanCtrl.PROT_RW AsanCtrl.F_FIXED (
  must_map AsanCtrl.K_PTRARR_RESERVE AsanCtrl.PROT_NONE AsanCtrl.F_NORES (fun b8 =>
  must_map 0x1000 AsanCtrl.PROT_RW AsanCtrl.F_ANON (fun _ =>
  must_map 0x10000 AsanCtrl.PROT_RW AsanCtrl.F_ANON (fun _ =>
  must_map 0x1000 AsanCtrl.PROT_RW AsanCtrl.F_ANON (fun _ =>
  must_map 0x1000 AsanCtrl.PROT_RW AsanCtrl.F_ANON (fun _ =>
  must_map 0x1000 AsanCtrl.PROT_RW AsanCtrl.F_ANON (fun v =>
  AsanCtrl.ev (AsanCtrl.AMunmap v 0x1000) (fun _ =>
  let top := AsanCtrl.rup (sp0 - 0xa0) AsanCtrl.PG in
  AsanCtrl.poison0 (top - AsanCtrl.STACK_SIZE) AsanCtrl.STACK_SIZE (
  must_map AsanCtrl.FAKESTACK_BYTES AsanCtrl.PROT_RW AsanCtrl.F_ANON (fun _ =>
  AsanCtrl.musl_startup_malloc (AsanCtrl.atop_of_sp sp0) (
  must_map 0x100000 AsanCtrl.PROT_RW AsanCtrl.F_ANON (fun _ =>
  must_map 0x800000 AsanCtrl.PROT_RW AsanCtrl.F_NORES (fun _ =>
  must_map 0x1000 AsanCtrl.PROT_RW AsanCtrl.F_ANON (fun _ =>
  must_map 0x1000 AsanCtrl.PROT_RW AsanCtrl.F_ANON (fun _ =>
  AsanCtrl.aret (AsanCtrl.ainit space_beg b8))))))))))))))))))))))).
Definition large_alloc {R} (ATOP : Z) (RESV : list (Z * Z)) (st : AsanCtrl.astate) (n : Z) (k : AsanCtrl.astate ->
  option AsanCtrl.achunk -> AsanCtrl.AM R) : AsanCtrl.AM R :=
  let map_size := sec_map_size n in
  AsanCtrl.ev (AsanCtrl.AMmap 0 map_size AsanCtrl.PROT_RW AsanCtrl.F_ANON) (fun mb =>
    if negb (AsanCtrl.mmap_answer_ok ATOP map_size mb) then AsanCtrl.aundef_ AsanCtrl.UBadAnswer (k st None)
    else if AsanCtrl.is_err mb then k st None
    else if negb (AsanCtrl.avoids_all mb map_size (RESV ++ AsanCtrl.asec_ranges st)) then AsanCtrl.aundef_
      AsanCtrl.UBadAnswer (k st None)
    else
    let ch := AsanCtrl.CSec mb map_size n in
    let st1 := AsanCtrl.set_nsec (AsanCtrl.a_nsec st + 1) st in
    if AsanCtrl.a_nsec st =? AsanCtrl.a_nres st then
      let a := AsanCtrl.a_ptr_array st + 8 * AsanCtrl.a_nres st in
      if AsanCtrl.K_PTRARR_RESERVE <? 8 * (AsanCtrl.a_nres st + AsanCtrl.K_CHUNKS_BLOCK) then AsanCtrl.aundef_
        (AsanCtrl.UCheck 42) (k st None) else
      AsanCtrl.ev (AsanCtrl.AMmap a AsanCtrl.K_PTRARR_COMMIT AsanCtrl.PROT_RW AsanCtrl.F_FIXED) (fun r =>
        if negb (AsanCtrl.fixed_answer_ok a r) then AsanCtrl.aundef_ AsanCtrl.UBadAnswer (k st None)
        else if AsanCtrl.is_err r then AsanCtrl.aundef_ AsanCtrl.USpin (k st None)
        else k (AsanCtrl.set_nres (AsanCtrl.a_nres st + AsanCtrl.K_CHUNKS_BLOCK) st1) (Some ch))
    else k st1 (Some ch)).
Definition amalloc (ATOP : Z) (RESV : list (Z * Z)) (st : AsanCtrl.astate) (n : Z) : AsanCtrl.AM (AsanCtrl.astate *
  option AsanCtrl.aptr) :=
  if (2^40 <? n) || (2^40 <? needed_size n) then AsanCtrl.aret (st, None)
  else
  let finish (st1 : AsanCtrl.astate) (ch : AsanCtrl.achunk) : AsanCtrl.AM (AsanCtrl.astate * option AsanCtrl.aptr) :=
    let id := AsanCtrl.a_next st1 in
    let st2 := AsanCtrl.set_next (N.succ id) (AsanCtrl.set_live (<[id := ch]> (AsanCtrl.a_live st1)) st1) in
    match ch with
    | AsanCtrl.CPrim _ _ => AsanCtrl.aret (st2, Some id)
    | AsanCtrl.CSec _ _ _ => AsanCtrl.poison0 (AsanCtrl.chunk_user_beg ch) (Z.land n (Z.lnot 7)) (AsanCtrl.aret (st2,
      Some id))
    end in
  if is_primary n then
    let c := AsanCtrl.class_id (needed_size n) in
    AsanCtrl.cache_alloc st c (fun st1 ok => if ok then finish st1 (AsanCtrl.CPrim c n) else AsanCtrl.aret (st1, None))
  else
    large_alloc ATOP RESV st n (fun st1 och => match och with Some ch => finish st1 ch | None => AsanCtrl.aret (st1,
      None) end).
End AsanCtrl.

Module AsanCtrl_2.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.Bool.Bool stdpp.gmap STree.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope Z_scope.
Local Open Scope stree_scope.
Import AsanCtrl.
Definition toy_oracle (cur : Z) (e : AsanCtrl.aev) : Z * Z :=
    match e with
    | AsanCtrl.ASetTid _ => (1234, cur)
    | AsanCtrl.ABrk a => if a =? 0 then (0x6a6000, cur) else (a, cur)
    | AsanCtrl.AMmap a len _ _ => if a =? 0 then (cur, cur + AsanCtrl.rup len AsanCtrl.PG) else (a, cur)
    | AsanCtrl.AMunmap _ _ => (0, cur)
    | AsanCtrl.AMprotect _ _ _ => (0, cur)
    | AsanCtrl.AUndef _ => (0, cur)
    end.
Definition run {R} (t : AsanCtrl.AM R) (cur : Z) := srun toy_oracle cur t.
Definition st0 := snd (run (astartup 0x6a3f48 0x7fffc0000000) 0x2aaaaaaab000).
Example startup_events :
    length (fst (fst (run (astartup 0x6a3f48 0x7fffc0000000) 0x2aaaaaaab000))) = 24%nat.
  Proof. vm_compute. reflexivity. Qed.
Example startup_spacebeg : AsanCtrl.a_space_beg st0 = 0x2aaaaae50000 /\ AsanCtrl.a_ptr_array st0 = 0x2acaaae5a000.
  Proof. vm_compute. split; reflexivity. Qed.
Example malloc_65536_events :
    map fst (fst (fst (run (amalloc AsanCtrl.ALLOC_TOP_MIN [] st0 65536) 0x2acaaca7a000)))
    = [AsanCtrl.AMmap 0 0x12000 AsanCtrl.PROT_RW AsanCtrl.F_ANON; AsanCtrl.AMmap 0x2acaaae5a000 0x20000 AsanCtrl.PROT_RW
      AsanCtrl.F_FIXED].
  Proof. vm_compute. reflexivity. Qed.
Definition st1 := fst (snd (run (amalloc AsanCtrl.ALLOC_TOP_MIN [] st0 65536) 0x2acaaca7a000)).
Example malloc_20_events :
    map fst (fst (fst (run (amalloc AsanCtrl.ALLOC_TOP_MIN [] st1 20) 0))) =
    [AsanCtrl.AMmap (0x2aaaaae50000 + 2 * 2^32) 0x40000 AsanCtrl.PROT_RW AsanCtrl.F_FIXED; AsanCtrl.AMmap
      (0x2aaaaae50000 + 2 * 2^32 + 0xE0000000) 0x40000 AsanCtrl.PROT_RW AsanCtrl.F_FIXED].
  Proof. vm_compute. reflexivity. Qed.
Example sizes : (AsanCtrl.class_id (needed_size 20), AsanCtrl.size_of_class 24, AsanCtrl.class_id 8192, needed_size
  65536, sec_map_size 65536, is_primary 64512, is_primary 64513)
                  = (2, 8192, 24, 69632, 0x12000, true, false).
  Proof. vm_compute. reflexivity. Qed.
End AsanCtrl_2.
