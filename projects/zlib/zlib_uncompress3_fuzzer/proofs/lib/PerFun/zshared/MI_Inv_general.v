(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions
   after its Requires). *)
(* Modified by Theorem Labs, 2026-12: 3 Local redefinitions of tactics from Stdlib's Zify and
   PreOmega, so its proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/MI_Inv.v, SHA-256
   a8730c3cacba33f62b882df720872e8575c2abe3d1e9beb7afdc0bdfe03781d6; items without data of
   asan_agrees_alloc_forced_only/Spec/MI_Inv.v; names of files that are joined now. *)
(* Modified by Theorem Labs, 2026-12: loads and names of other files brought up to date. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/zshared/MI_Inv_general.v, SHA-256
   23c076132286d969a7eff113eae51c0fa5971d95a6e70e4b56844b5da32d64bd; with the module paths of this target. *)
(* 1 module: definitions, lemmas and tactics that hold no data of the program, from MI_Inv (MI_Inv). *)
From Stdlib Require ZArith.ZArith NArith.NArith Lists.List Bool.Bool micromega.Lia Sorting.Permutation.
From stdpp Require gmap.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require MallocAnd3More
  KInv.

Module MI_Inv.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.Bool.Bool Stdlib.micromega.Lia
  Stdlib.Sorting.Permutation stdpp.gmap MallocAnd3More.Malloc KInv.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope Z_scope.
Definition MR (st : mstate) (m : aptr) : meta := get_meta_rec st m.
Definition cnt_of (r : meta) : Z := m_last_idx r + 1.
Definition gbase (r : meta) : aptr := default (0%N, 0) (m_mem r).
Definition sstart (r : meta) (i : Z) : Z := snd (gbase r) + UNIT + get_stride r * i.
Definition hosts (st : mstate) (b m : aptr) : Prop :=
  exists ai, s_groups st !! b = Some (mkGhdr (Some m) ai).
Definition live_group (st : mstate) (m : aptr) : Prop := exists b, hosts st b m.
Definition blk : Type := (cptr * Z * Z)%type.
Definition bslot (b : blk) : cptr := fst (fst b).
Definition boff (b : blk) : Z := snd (fst b).
Definition bsize (b : blk) : Z := snd b.
Fixpoint bl_remove (c : cptr) (l : list blk) : list blk :=
  match l with
  | [] => []
  | b :: l' => if aptr_eqb (bslot b) c then l' else b :: bl_remove c l'
  end.
Definition tbit (m i : Z) : bool := Z.testbit m i.
Definition zsum (l : list Z) : Z := fold_right Z.add 0 l.
Definition gcnt (st : mstate) (sc : Z) : Z :=
  zsum (map (fun bh : aptr * ghdr =>
               match g_meta (snd bh) with
               | Some m => if m_sizeclass (MR st m) =? sc then cnt_of (MR st m) else 0
               | None => 0
               end) (map_to_list (s_groups st))).
Definition frontier (st : mstate) (rid : N) (r : region) : Z :=
  match c_avail_meta_areas (s_ctx st) with
  | Some (rid0, off0) => if (rid0 =? rid)%N then off0 else r_len r
  | None => r_len r
  end.
Definition is_metakind (r : region) : Prop := r_kind r = RKBrk \/ r_kind r = RKMeta.
Definition mslot (a : aptr) (k : Z) : aptr := aadd a (AREA_HDR + META_SIZE * k).
Fixpoint linked (st : mstate) (l : list aptr) : Prop :=
  match l with
  | x :: ((y :: _) as t) => m_next (MR st x) = Some y /\ m_prev (MR st y) = Some x /\ linked st t
  | _ => True
  end.
Definition dll (st : mstate) (l : list aptr) : Prop :=
  match l with [] => True | a :: _ => linked st (l ++ [a]) end.
Definition head_of (l : list aptr) : optr := match l with [] => None | m :: _ => Some m end.
Record extras : Type := mkX {
  x_idle : list aptr;
  x_zomb : list aptr;
  x_pend : option aptr;
  x_orph : option N;
  x_fresh : option aptr
}.
Definition x0 : extras := mkX [] [] None None None.
Definition one5 (A B C D E : Prop) : Prop :=
  (A \/ B \/ C \/ D \/ E)
  /\ ~ (A /\ B) /\ ~ (A /\ C) /\ ~ (A /\ D) /\ ~ (A /\ E)
  /\ ~ (B /\ C) /\ ~ (B /\ D) /\ ~ (B /\ E)
  /\ ~ (C /\ D) /\ ~ (C /\ E) /\ ~ (D /\ E).
Definition byte_of (x : Z) (k : Z) : Z := Z.land (Z.shiftr x (8 * k)) 255.
Section INV.
Variable X : extras.
Variable st : mstate.
Variable L : mled.
Variable BL : list blk.
Variable LS : lhead -> list aptr.
Let cx := s_ctx st.
Let R := MR st.
Definition in_list (m : aptr) : Prop := exists h, In m (LS h).
Record inv_R : Prop := mkIR {
  ir_ids : forall rid r, s_regions st !! rid = Some r -> (rid < s_next_rid st)%N;
  ir_shape : forall rid r, s_regions st !! rid = Some r ->
      0 < r_base r /\ r_base r mod PGSZ = 0 /\ 0 < r_len r /\ r_len r < LEN_MAX
      /\ r_base r + round_up_pg (r_len r) <= s_atop st
      /\ (is_metakind r -> r_len r mod PGSZ = 0 /\ 2 * PGSZ <= r_len r);
  ir_disj : forall rid1 rid2 r1 r2, s_regions st !! rid1 = Some r1 -> s_regions st !! rid2 = Some r2 -> rid1 <> rid2 ->
      let '(b1, l1) := region_live_range r1 in let '(b2, l2) := region_live_range r2 in
      b1 + l1 <= b2 \/ b2 + l2 <= b1;
  ir_resv : ld_resv L = s_reserved st /\ ld_atop L = s_atop st /\ 0 < s_atop st <= atop_hi;
  ir_groups : Permutation (ld_groups L)
      (map (fun kr => (r_base (snd kr), r_len (snd kr)))
           (List.filter (fun kr => match r_kind (snd kr) with RKGroup => true | _ => false end) (map_to_list (s_regions st))));
  ir_metas : Permutation (ld_metas L)
      (map (fun kr => (r_base (snd kr), r_len (snd kr), frontier st (fst kr) (snd kr) / PGSZ - 1))
           (List.filter (fun kr => match r_kind (snd kr) with RKMeta => true | _ => false end) (map_to_list (s_regions st))));
  ir_metalen : forall rid r, s_regions st !! rid = Some r -> r_kind r = RKMeta ->
      (exists j, 1 <= j /\ r_len r = 2^j * PGSZ)
      /\ PGSZ <= frontier st rid r <= r_len r /\ frontier st rid r mod PGSZ = 0;
  ir_brkfront : forall rid r, s_regions st !! rid = Some r -> r_kind r = RKBrk -> frontier st rid r = r_len r;
  ir_shift : 0 <= c_meta_alloc_shift cx /\
      (c_meta_alloc_shift cx = 0 \/
       exists rid r, s_regions st !! rid = Some r /\ r_kind r = RKMeta /\ r_len r = 2^(c_meta_alloc_shift cx) * PGSZ);
  ir_brkreg : forall b l, ld_brkreg L = Some (b, l) <->
      exists rid r, s_regions st !! rid = Some r /\ r_kind r = RKBrk /\ r_base r = b /\ r_len r = l;
  ir_brk1 : forall rid1 rid2 r1 r2, s_regions st !! rid1 = Some r1 -> s_regions st !! rid2 = Some r2 ->
      r_kind r1 = RKBrk -> r_kind r2 = RKBrk -> rid1 = rid2;
  ir_brk : match c_brk cx with
      | BrkUntried => ld_brk L = BPUntried /\ forall rid r, s_regions st !! rid = Some r -> r_kind r <> RKBrk
      | BrkLive rid off => ld_brk L = BPLive /\
          exists r, s_regions st !! rid = Some r /\ r_kind r = RKBrk /\ r_len r = off
      | BrkDead => ld_brk L = BPDead
      end;
  ir_cursor : 0 <= c_avail_meta_area_count cx /\
      (0 < c_avail_meta_area_count cx -> c_avail_meta_areas cx <> None) /\
      (forall rid off, c_avail_meta_areas cx = Some (rid, off) ->
       exists r, s_regions st !! rid = Some r /\ is_metakind r /\ PGSZ <= off /\ off mod PGSZ = 0
         /\ off + c_avail_meta_area_count cx * PGSZ = r_len r
         /\ (0 < c_avail_meta_area_count cx -> r_kind r = RKMeta));
  ir_orph : forall rid, x_orph X = Some rid ->
      exists r, s_regions st !! rid = Some r /\ r_kind r = RKGroup /\ forall b, fst b = rid -> s_groups st !! b = None
}.
Record inv_M : Prop := mkIM {
  im_zero : forall m, m_mem (R m) = None ->
      R m = mkMeta (m_prev (R m)) (m_next (R m)) None 0 0 0 0 0 0;
  im_group : forall m b, m_mem (R m) = Some b -> hosts st b m \/ In m (x_zomb X);
  im_hdr : forall b h, s_groups st !! b = Some h ->
      exists m, g_meta h = Some m /\ m_mem (R m) = Some b /\ 0 <= g_active_idx h <= m_last_idx (R m);
  im_idle : forall m, In m (x_idle X) -> s_metas st !! m = Some meta0 /\ ~ in_list m;
  im_zomb : forall z, In z (x_zomb X) ->
      ~ in_list z /\ m_next (R z) = None /\ m_prev (R z) = None /\
      exists b, m_mem (R z) = Some b /\ s_groups st !! b = None
}.
Record inv_L : Prop := mkIL {
  il_head : forall h, get_head st h = head_of (LS h);
  il_dll : forall h, dll st (LS h);
  il_nodup : forall h, NoDup (LS h);
  il_disj : forall h1 h2 m, In m (LS h1) -> In m (LS h2) -> h1 = h2;
  il_link : forall m, (in_list m <-> m_next (R m) <> None) /\ (m_next (R m) = None -> m_prev (R m) = None);
  il_free : forall m, In m (LS LFree) -> R m = mkMeta (m_prev (R m)) (m_next (R m)) None 0 0 0 0 0 0;
  il_active : forall sc m, In m (LS (LActive sc)) -> 0 <= sc < 48 /\ live_group st m /\ m_sizeclass (R m) = sc;
  il_keys : forall h, LS h <> [] -> match h with LFree => True | LActive sc => 0 <= sc < 48 end
}.
Definition SHd (rid : N) : shadow := get_shadow st rid.
Definition known (p : aptr) (v : Z) : Prop := cell_read (SHd (fst p)) (snd p) = Known v.
Definition unknown (p : aptr) : Prop := exists h, cell_read (SHd (fst p)) (snd p) = Unknown h.
Record inv_SH : Prop := mkISH {
  ish_dom : forall rid sh, s_shadow st !! rid = Some sh -> exists r, s_regions st !! rid = Some r /\ r_kind r = RKGroup;
  ish_ticks : forall rid sh, s_shadow st !! rid = Some sh ->
      (forall o v t, r_cells sh !! o = Some (v, t) -> 0 <= v < 256 /\ (t <= s_tick st)%N)
      /\ (forall u hl ch, r_hav sh !! u = Some hl -> In ch hl -> (snd ch <= s_tick st)%N)
      /\ (forall pg t, r_havp sh !! pg = Some t -> (t <= s_tick st)%N);
  ish_hdr0 : forall b m i, hosts st b m -> 0 <= i <= cnt_of (R m) -> known (fst b, sstart (R m) i - IB) 0;
  ish_ghdr : forall b m o, hosts st b m -> 0 <= o < 12 -> unknown (fst b, snd b + o);
  ish_nest : forall b m p i, hosts st b m -> m_maplen (R m) = 0 -> s_slots st !! b = Some (p, i) ->
      let q := (snd b - snd (gbase (R p)) - UNIT) / UNIT in
      (exists v3, known (fst b, snd b - 3) v3 /\ Z.land v3 31 = i /\ 0 <= v3 < 256)
      /\ known (fst b, snd b - 2) (byte_of q 0) /\ known (fst b, snd b - 1) (byte_of q 1) /\ 0 <= q < 2^16;
  ish_blk : forall k m i, In k BL -> s_slots st !! (bslot k) = Some (m, i) ->
      let rid := fst (bslot k) in
      let p := snd (bslot k) + UNIT * boff k in
      let e := snd (bslot k) + get_stride (R m) - IB in
      let res := e - p - bsize k in
      let q := (p - snd (gbase (R m)) - UNIT) / UNIT in
      known (rid, p - 4) 0
      /\ known (rid, p - 3) (i + 32 * Z.min res 5)
      /\ known (rid, p - 2) (byte_of q 0) /\ known (rid, p - 1) (byte_of q 1) /\ 0 <= q < 2^16
      /\ (5 <= res -> known (rid, e - 4) (byte_of res 0) /\ known (rid, e - 3) (byte_of res 1)
                    /\ known (rid, e - 2) (byte_of res 2) /\ known (rid, e - 1) (byte_of res 3)
                    /\ known (rid, e - 5) 0 /\ res < 2^32)
      /\ (0 < res -> known (rid, e - res) 0)
      /\ (forall a, p <= a < p + bsize k -> unknown (rid, a))
}.
End INV.
End MI_Inv.
