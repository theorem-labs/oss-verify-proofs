(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/LB_Inv.v, SHA-256
   5fb46a2ffb1ca6a426c64317e6b6acd89bca7c4ae90f6d2ec7176a2e01d14a8f; only the target's name and the library's path;
   names of files that are joined now. *)
(* Modified by Theorem Labs, 2026-12: loads and names of other files brought up to date. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/LB_Inv.v, SHA-256
   21045310d01f6bf09f8465449130fd15658eb1ecb8890e02f553d4f5309170be; with the module paths of this target. *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From stdpp Require Import gmap.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require MI_Inv_general.
Import MI_Inv_general.MI_Inv.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require STree
  MallocAnd3More
  KInv MI_Inv.
Import STree MallocAnd3More.Malloc KInv
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.MI_Inv
  MallocAnd3More.LB_Tables.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.


Definition zlen {A} (l : list A) : Z := Z.of_nat (length l).
Definition zcount {A} (f : A -> bool) (l : list A) : Z := zlen (List.filter f l).

Section Q.
Variable st : mstate.
Variable BL : list blk.
Let R := MR st.

Definition cls (m : aptr) : Z := m_sizeclass (R m).
Definition stdg (m : aptr) : bool := (cnt_of (R m) =? cmax (cls m)) && (get_stride (R m) =? S_ (cls m)).

Definition groups_l : list (aptr * ghdr) := map_to_list (s_groups st).
Definition regions_l : list (N * region) := map_to_list (s_regions st).
Definition gmetas : list (aptr * aptr) :=
  flat_map (fun bh : aptr * ghdr => match g_meta (snd bh) with Some m => [(m, fst bh)] | None => [] end) groups_l.

Definition slotcls (s : aptr) : option Z :=
  match s_slots st !! s with Some (p, _) => Some (cls p) | None => None end.

Definition nsc (c : Z) : Z :=
  zsum (map (fun mb => if (cls (fst mb) =? c) && negb (stdg (fst mb)) then cnt_of (R (fst mb)) else 0) gmetas).
Definition nstd (c : Z) : Z := zcount (fun mb => (cls (fst mb) =? c) && stdg (fst mb)) gmetas.
Definition hosted (c : Z) : Z :=
  zcount (fun mb => (m_maplen (R (fst mb)) =? 0) && match slotcls (snd mb) with Some c' => c' =? c | None => false end) gmetas.
Definition ngroups : Z := zlen gmetas.

Definition isbig (k : blk) : bool := MMAP_THRESHOLD <=? bsize k.
Definition LR (c : Z) : Z := zcount (fun k => negb (isbig k) && (size_to_class (bsize k) =? c)) BL.
Definition LS (c : Z) : Z := zcount (fun k => match slotcls (bslot k) with Some c' => c' =? c | None => false end) BL.
Definition MIS (c : Z) : Z :=
  zcount (fun k => match slotcls (bslot k) with Some c' => (c' =? c) && (size_to_class (bsize k) =? c - 1) | None => false end) BL.
Definition n63 : Z := zcount isbig BL.
Definition R63 : Z := zsum (map (fun k => if isbig k then round_up_pg (bsize k + IB + UNIT) else 0) BL).

Definition ncarved : Z := zlen (map_to_list (s_metas st)).
Definition is_metakind_b (r : region) : bool := match r_kind r with RKGroup => false | _ => true end.
Definition apages : Z :=
  zsum (map (fun kr : N * region => if is_metakind_b (snd kr) then frontier st (fst kr) (snd kr) / PGSZ - 1 else 0) regions_l).
Definition brk_pages : Z :=
  zsum (map (fun kr : N * region => match r_kind (snd kr) with RKBrk => r_len (snd kr) / PGSZ | _ => 0 end) regions_l).
Definition meta_bytes : Z :=
  zsum (map (fun kr : N * region => match r_kind (snd kr) with RKMeta => r_len (snd kr) | _ => 0 end) regions_l).
Definition group_bytes : Z :=
  zsum (map (fun kr : N * region => match r_kind (snd kr) with RKGroup => round_up_pg (r_len (snd kr)) | _ => 0 end) regions_l).
End Q.


Definition CAP0 (P : Z -> Z) (c : Z) : Z := P c + 14 + (if c <=? 23 then 160 * c else 0).
Definition guests : list Z := [0; 1; 2; 3; 4; 5; 6].
Definition HOSTSTD (P : Z -> Z) (c : Z) : Z :=
  zsum (map (fun c' => if bighost c' =? c then (CAP0 P c' + 32) / cmax c' else 0) guests).
Definition CAP (P : Z -> Z) (c : Z) : Z := CAP0 P c + HOSTSTD P c.
Definition NG (P : Z -> Z) : Z := zsum (map (fun c => (CAP P c + 32) / cmax c + 160) classes) + P 63.
Definition NCAP (P : Z -> Z) : Z := NG P + 4.

Definition PHI (P : Z -> Z) : Z :=
  zsum (map (fun c => if std_nested c then 0 else std_len c * ((CAP P c + 32) / cmax c)) classes)
  + zsum (map (fun c => 160 * (S_ c + 4111)) classes)
  + PGSZ * (5 * NCAP P / 101 + 8)
  + 3 * PGSZ.

Definition NGM (P : Z -> Z) : Z := zsum (map (fun c => if std_nested c then 0 else (CAP P c + 32) / cmax c) classes).
Definition NCNT (P : Z -> Z) : Z := NGM P + 48 * 159 + P 63 + 36.
Definition PQOK (P : Z -> Z) : Prop := NCAP P <= 2^22 /\ NCNT P + 4 <= 2^17.


Section INVQ.
Variable X : extras.
Variable st : mstate.
Variable BL : list blk.
Let R := MR st.
Let cx := s_ctx st.

Record AQ (P : Z -> Z) : Prop := mkAQ {
  aq_live : forall c, 0 <= c < 48 -> LR BL c <= P c;
  aq_slots : forall c, 0 <= c < 48 -> gcnt st c <= CAP P c + 32;
  aq_big : n63 BL <= P 63;
  aq_carved : ncarved st <= NCAP P;
  aq_P : forall c, 0 <= P c;
  aq_pq : PQOK P
}.
End INVQ.
