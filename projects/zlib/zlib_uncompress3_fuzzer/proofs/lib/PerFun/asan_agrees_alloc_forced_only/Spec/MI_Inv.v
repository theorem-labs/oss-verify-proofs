(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions
   after its Requires). *)
(* Modified by Theorem Labs, 2026-12: 3 Local redefinitions of tactics from Stdlib's Zify and
   PreOmega, so its proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/MI_Inv.v, SHA-256
   a8730c3cacba33f62b882df720872e8575c2abe3d1e9beb7afdc0bdfe03781d6; only the target's name and the library's path;
   names of files that are joined now. *)
(* Modified by Theorem Labs, 2026-12: one definition that nothing uses left out; loads and names of other files brought
   up to date. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/MI_Inv.v, SHA-256
   ed738c6fdbbf8875790f3be76aeebdb77e08bd367ab71755a9a244120ad33297; with the module paths of this target. *)
From Stdlib Require Import ZArith NArith List Bool Lia Permutation.
From stdpp Require Import gmap.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require STree
  MallocAnd3More
  KInv.
Import STree MallocAnd3More.Malloc KInv.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require MI_Inv_general.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Local Ltac Z.euclidean_division_equations_cleanup ::= zify_cheap_cleanup.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.


From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Import MI_Inv_general.MI_Inv.
Definition gend (r : meta) : Z := sstart r (cnt_of r).

Lemma slot_start'_sstart r i : slot_start' r i = (fst (gbase r), sstart r i).
Proof. unfold slot_start', sstart, gbase, aadd. destruct (m_mem r) as [[? ?]|]; cbn; f_equal; lia. Qed.


Section INV.
Variable X : extras.
Variable st : mstate.
Variable L : mled.
Variable BL : list blk.
Variable LS : lhead -> list aptr.
Let cx := s_ctx st.
Let R := MR st.
Local Abbreviation in_list := (MI_Inv_general.MI_Inv.in_list LS).

Local Abbreviation inv_R := (MI_Inv_general.MI_Inv.inv_R X st L).
Record inv_A : Prop := mkIA {
  ia_ctx : 0 <= c_mmap_counter cx < 2^32 /\ 0 <= c_seq cx < 256
      /\ (forall i v, c_bounces cx !! i = Some v -> 0 <= i < 32 /\ 0 <= v < 256)
      /\ (forall i v, c_unmap_seq cx !! i = Some v -> 0 <= i < 32 /\ 0 <= v < 256);
  ia_secret : 0 <= s_secret st < 2^64 /\
      ((c_init_done cx = 0 /\ c_secret cx = 0 /\ s_areas st = ∅) \/ (c_init_done cx = 1 /\ c_secret cx = s_secret st));
  ia_areas : forall a ar, s_areas st !! a = Some ar ->
      (exists r, s_regions st !! (fst a) = Some r /\ is_metakind r /\ snd a mod PGSZ = 0 /\ PGSZ <= snd a
                 /\ snd a + PGSZ <= frontier st (fst a) r)
      /\ a_check ar = c_secret cx /\ a_nslots ar = NSLOTS
      /\ (forall a', a_next ar = Some a' -> s_areas st !! a' <> None);
  ia_head : forall h, c_meta_area_head cx = Some h -> s_areas st !! h <> None;
  ia_tail : forall t, c_meta_area_tail cx = Some t -> s_areas st !! t <> None;
  ia_tail0 : c_meta_area_tail cx = None -> s_areas st = ∅ /\ c_avail_meta_count cx = 0;
  ia_metas : forall m mr, s_metas st !! m = Some mr ->
      exists a ar k, s_areas st !! a = Some ar /\ 0 <= k < NSLOTS /\ m = mslot a k;
  ia_avail : 0 <= c_avail_meta_count cx <= NSLOTS /\
      (0 < c_avail_meta_count cx ->
       exists a, c_meta_area_tail cx = Some a /\
         c_avail_meta cx = Some (mslot a (NSLOTS - c_avail_meta_count cx)) /\
         forall k, NSLOTS - c_avail_meta_count cx <= k < NSLOTS -> s_metas st !! (mslot a k) = None);
  ia_availptr : forall q, c_avail_meta cx = Some q ->
      exists r, s_regions st !! (fst q) = Some r /\ is_metakind r;
  ia_usage : forall sc, 0 <= sc < 48 -> usage st sc = gcnt st sc;
  ia_usage_keys : forall sc v, c_usage cx !! sc = Some v -> 0 <= sc < 48;
  ia_active_keys : forall sc g, c_active cx !! sc = Some g -> 0 <= sc < 48
}.

Local Abbreviation inv_M := (MI_Inv_general.MI_Inv.inv_M X st LS).
Local Abbreviation inv_L := (MI_Inv_general.MI_Inv.inv_L st LS).
Record group_ok (m b : aptr) (ai : Z) : Prop := mkG {
  g_present : s_metas st !! m <> None;
  g_li : 0 <= m_last_idx (R m) <= 31;
  g_ai : 0 <= ai <= m_last_idx (R m);
  g_sc : (0 <= m_sizeclass (R m) < 48 /\ m_maplen (R m) <= 256)
         \/ (m_sizeclass (R m) = 63 /\ m_last_idx (R m) = 0 /\ m_maplen (R m) <> 0 /\ ~ in_list m);
  g_freeable : m_freeable (R m) = 1;
  g_maplen : 0 <= m_maplen (R m);
  g_masks : 0 <= m_avail (R m) /\ 0 <= m_freed (R m)
      /\ (forall i, 0 <= i -> tbit (m_avail (R m)) i = true -> i <= ai)
      /\ (forall i, 0 <= i -> tbit (m_freed (R m)) i = true -> i <= m_last_idx (R m))
      /\ (forall i, 0 <= i -> tbit (m_avail (R m)) i = true -> tbit (m_freed (R m)) i = true -> False)
      /\ (forall i, ai < i <= m_last_idx (R m) -> tbit (m_freed (R m)) i = true);
  g_partial : x_fresh X <> Some m -> ai < m_last_idx (R m) -> In m (LS (LActive (m_sizeclass (R m))));
  g_unlisted : x_fresh X <> Some m -> m_sizeclass (R m) < 48 -> ~ in_list m -> m_avail (R m) = 0 /\ m_freed (R m) = 0;
  g_rest : x_fresh X <> Some m -> forall sc, In m (LS (LActive sc)) -> Some m <> head_of (LS (LActive sc)) ->
      m_avail (R m) = 0 /\ m_freed (R m) <> 0;
  g_stride : m_sizeclass (R m) < 48 ->
      (get_stride (R m) <= UNIT * size_class (m_sizeclass (R m)) \/ 28 <= m_sizeclass (R m))
      /\ (m_last_idx (R m) = 0 -> m_maplen (R m) <> 0 /\ 27 <= m_sizeclass (R m))
      /\ get_stride (R m) * cnt_of (R m) < 2^20;
  g_under : x_fresh X <> Some m -> m_sizeclass (R m) < 48 -> get_stride (R m) < UNIT * size_class (m_sizeclass (R m)) ->
      m_avail (R m) = 0 /\ m_freed (R m) = 0;
  g_align : 0 <= snd b /\ snd b mod UNIT = 0;
  g_top : m_maplen (R m) <> 0 ->
      snd b = 0 /\ exists r, s_regions st !! (fst b) = Some r /\ r_kind r = RKGroup
        /\ m_maplen (R m) * 4096 = round_up_pg (r_len r) /\ gend (R m) <= m_maplen (R m) * 4096;
  g_nest : m_maplen (R m) = 0 ->
      exists p i, s_slots st !! b = Some (p, i) /\ fst (gbase (R p)) = fst b
        /\ gend (R m) <= sstart (R p) i + get_stride (R p)
        /\ m_sizeclass (R m) < m_sizeclass (R p) < 48
        /\ get_stride (R p) = UNIT * size_class (m_sizeclass (R p));
  g_full0 : m_sizeclass (R m) = 0 -> ai = m_last_idx (R m)
}.

Record inv_G : Prop := mkIG {
  ig_ok : forall m b ai, s_groups st !! b = Some (mkGhdr (Some m) ai) -> group_ok m b ai;
  ig_nometa : forall b ai, s_groups st !! b = Some (mkGhdr None ai) -> False;
  ig_onepartial : forall m1 m2 b1 b2 ai1 ai2,
      s_groups st !! b1 = Some (mkGhdr (Some m1) ai1) -> s_groups st !! b2 = Some (mkGhdr (Some m2) ai2) ->
      ai1 < m_last_idx (R m1) -> ai2 < m_last_idx (R m2) -> m_sizeclass (R m1) = m_sizeclass (R m2) -> m1 = m2;
  ig_top : forall rid r, s_regions st !! rid = Some r -> r_kind r = RKGroup -> x_orph X <> Some rid ->
      exists m, hosts st (rid, 0) m /\ m_maplen (R m) <> 0;
  ig_region : forall b h, s_groups st !! b = Some h -> exists r, s_regions st !! (fst b) = Some r /\ r_kind r = RKGroup
}.

Record inv_S : Prop := mkIS {
  is_valid : forall s m i, s_slots st !! s = Some (m, i) ->
      live_group st m /\ 0 <= i <= m_last_idx (R m) /\ s = slot_start' (R m) i;
  is_total : forall b m i, hosts st b m -> 0 <= i <= m_last_idx (R m) ->
      s_slots st !! (slot_start' (R m) i) = Some (m, i);
  is_part : forall b m ai i, s_groups st !! b = Some (mkGhdr (Some m) ai) -> 0 <= i <= m_last_idx (R m) ->
      let s := slot_start' (R m) i in
      one5 (tbit (m_avail (R m)) i = true)
           (tbit (m_freed (R m)) i = true)
           (In s (map bslot BL))
           (s_groups st !! s <> None)
           (x_pend X = Some s);
  is_pend : forall s, x_pend X = Some s -> s_slots st !! s <> None;
  is_nodup : NoDup (map bslot BL);
  is_blocks : forall k, In k BL ->
      exists m i, s_slots st !! (bslot k) = Some (m, i)
        /\ 0 <= boff k <= 255 /\ 0 <= bsize k /\ UNIT * boff k + bsize k <= get_stride (R m) - IB
}.


Local Abbreviation inv_SH := (MI_Inv_general.MI_Inv.inv_SH st BL).
Definition INVL : Prop := inv_R /\ inv_A /\ inv_M /\ inv_L /\ inv_G /\ inv_S /\ inv_SH.
End INV.

Definition INV (X : extras) (st : mstate) (L : mled) (BL : list blk) : Prop :=
  exists LS, INVL X st L BL LS.

