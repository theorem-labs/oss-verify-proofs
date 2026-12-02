(*                                 (             's assignment       ;                            ; RULING    ): D17b/DU/Tr2/Sp/ZtLawsU.v
   = the 11-15 D17b/DU/ZtLawsU.v (md5                                 , the same text as       's r2a K00 copy) over the r2 UBSan
   vocabulary: ONLY its imports and qualified names re-pointed (                   ), as            's plain twin
   D17b/DP/Tr2/Sp/ZtLawsP (3a863879): D17b.DU ZtRepU ->       's D17b.DU.Tr2.Sp ZtRepU (166639ee; also inside the qualified
   name of zbytes); D17b.DslSpec LibRepU ArmStmtU -> D17b.DU.Tr2 LibRepP ArmStmtP (LibRepU.ihdr_range -> LibRepP.ihdr_range,
   ArmStmtU.lib_arena -> ArmStmtP.lib_arena). Statements, names and the record ztlawsU unchanged. Module
   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp.ZtLawsU. *)
(*              (Part D, M4,           ): the trep laws the ARMS cite beyond LibRepU's six (statement level, NO proofs;
   unit-d proves them for DU/ZtRepU.v's trep). One name per law, so every walker states the same hypothesis and
   re-points it to unit-d's proof later. Shape rule: the arm proves the representation PIECE for the new table
   (head_rep / ihdr_rep / the window cells) and a frame; the law turns that into trep for the updated table.
   trep cannot mention zt_next_hid (LibRepU.trep_t), so a new header's id freshness is a premise, which the arm takes
   from the model invariant (ids < zt_next_hid, from 1). *)
(* r3 (                 ): + TREP_HEAD_READ (additive Definition; record unchanged).
   r2 (          ,             ;        's arm-20 findings): TREP_IBUF_PUT gains "the view adds no buffer the header lacks";
   NEW TREP_HEAD_PUT_SYNC (inflate's write-back hd_put_sync, buffers kept or CLEARED: bufs_kept), record field
   ztl_head_put_sync. TREP_HEAD_PUT (plain hd_put, same_bufs) is unchanged. Against ZtRepU r3 (cleared buffers through the
   driver view). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface GzHeader.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Malloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require Import DUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp Require Import ZtRepU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2 Require LibRepP ArmStmtP.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).

(** r2 (unit-d       , ruled       ): no library-arena byte is one of dsl.c's 48 ihdr bytes. Without it WIN_SET / SET_IHDR /
    HEAD_PUT(_SYNC) are false (a frame would leave the overlap unprotected); arms get it from RHEAP (LibRepU.rheap_not_statics). *)
Definition ihdr_apart (LA : list block) : Prop :=
  forall a, Malloc_iface.in_block (ArmStmtP.lib_arena LA) a -> ~ LibRepP.ihdr_range a.

(** *** sc_win (      , arm 24 = the only arm that writes it) *)
Definition TREP_WIN_GET : Prop :=
  forall m t LA HA, trep m t LA HA ->
    exists b, sc_win_blk LA = Some b /\ rw_cells psegs m (blk_addr b + 16) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp.ZtRepU.zbytes (win_bytes t)].
Definition TREP_WIN_SET : Prop :=
  forall (m m' : mem) t LA HA b w, trep m t LA HA -> ihdr_apart LA -> sc_win_blk LA = Some b ->
    rw_cells psegs m' (blk_addr b + 16) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp.ZtRepU.zbytes (win_bytes (DslZlib.zt_set_win t w))] ->
    (forall a, tfp t LA HA a -> ~ (blk_addr b + 16 <= a < blk_addr b + 16 + Z.of_N DslZlib.SC_WIN) -> m' (wa a) = m (wa a)) ->
    trep m' (DslZlib.zt_set_win t w) LA HA.
Definition TREP_WIN_TFP : Prop :=
  forall t w LA HA a, tfp (DslZlib.zt_set_win t w) LA HA a <-> tfp t LA HA a.

(** *** ihdr (       , arm 18: after an accepted inflateGetHeader the driver copies the request record) *)
Definition TREP_SET_IHDR : Prop :=
  forall (m m' : mem) t LA HA id, trep m t LA HA -> ihdr_apart LA -> In id (map fst (DslZlib.zt_heads t)) ->
    ihdr_rep m' (DslZlib.zt_set_ihdr t id) HA ->
    (forall a, tfp t LA HA a -> ~ LibRepP.ihdr_range a -> m' (wa a) = m (wa a)) ->
    trep m' (DslZlib.zt_set_ihdr t id) LA HA.

(** *** a new header (arm 8 def_header: dsl_zalloc 80 + the dup'd buffers, hd_new; arm 18 inf_header: the same with
    zeroed *_max output buffers, hd_new + ib_put). New grants join the HEAD of the arena chain; HA gains exactly the new
    id's keys. *)
Definition TREP_NEW_HEAD : Prop :=
  forall (m m' : mem) t LA LA' HA HA' g pre,
    trep m t LA HA ->
    0 < fst (DslZlib.zt_new_head t g) -> ~ In (fst (DslZlib.zt_new_head t g)) (map fst (DslZlib.zt_heads t)) ->
    (* nor a stale driver view under the new id (model invariant: ibufs ids are header ids) *)
    ~ In (fst (DslZlib.zt_new_head t g)) (map fst (DslZlib.zt_ibufs t)) ->
    LA' = pre ++ LA ->
    (let id := fst (DslZlib.zt_new_head t g) in
     forall k, k <> id -> k <> hkey id 1 -> k <> hkey id 2 -> k <> hkey id 3 -> HA' k = HA k) ->
    head_rep m' LA' HA' (fst (DslZlib.zt_new_head t g), g) ->
    ranges_apart (trep_ranges (snd (DslZlib.zt_new_head t g)) LA' HA') ->
    (forall a, tfp t LA HA a -> m' (wa a) = m (wa a)) ->
    trep m' (snd (DslZlib.zt_new_head t g)) LA' HA'.

(** the driver's view of a new inflate header's buffers (arm 18's ib_put right after hd_new) *)
Definition TREP_IBUF_PUT : Prop :=
  forall (m : mem) t LA HA id b, trep m t LA HA ->
    (* r2 (unit-d       ): not the header ihdr names (else a cleared buffer's saved pointer loses its view); arm 18's id is
       fresh, ihdr is 0 or an old id *)
    DslZlib.zt_ihdr t <> id ->
    (let g := DslZlib.hd_lookup (DslZlib.zt_heads t) id in
     (forall l, gzh_extra g = Some l -> DslZlib.ib_extra b = Some l)
     /\ (forall l, gzh_name g = Some l -> DslZlib.ib_name b = Some l)
     /\ (forall l, gzh_comment g = Some l -> DslZlib.ib_comm b = Some l)
     (* r2 (ZtRepU r3's view buffers): a fresh view adds no buffer the header lacks (arm 18: both are the grants) *)
     /\ (gzh_extra g = None -> DslZlib.ib_extra b = None) /\ (gzh_name g = None -> DslZlib.ib_name b = None)
     /\ (gzh_comment g = None -> DslZlib.ib_comm b = None)) ->
    trep m (DslZlib.zt_set_ibufs t (DslZlib.ib_update (DslZlib.zt_ibufs t) id b)) LA HA.

(** *** a header rewritten in place (arm 18's hd_put after inflateGetHeader: done = 0; arm 20's hd_put_sync after
    inflate: the decoded fields and the buffers' bytes). Same buffers (same pointers and lengths), new contents. *)
Definition same_bufs (g g' : gz_header) : Prop :=
  (forall l, gzh_extra g = Some l -> exists l', gzh_extra g' = Some l' /\ length l' = length l)
  /\ (gzh_extra g = None -> gzh_extra g' = None)
  /\ (forall l, gzh_name g = Some l -> exists l', gzh_name g' = Some l' /\ length l' = length l)
  /\ (gzh_name g = None -> gzh_name g' = None)
  /\ (forall l, gzh_comment g = Some l -> exists l', gzh_comment g' = Some l' /\ length l' = length l)
  /\ (gzh_comment g = None -> gzh_comment g' = None)
  (* the caps ihdr_rep copies (inflate never changes them) *)
  /\ gzh_extra_max g' = gzh_extra_max g /\ gzh_name_max g' = gzh_name_max g /\ gzh_comm_max g' = gzh_comm_max g.
Definition TREP_HEAD_PUT : Prop :=
  forall (m m' : mem) t LA HA id g', trep m t LA HA -> ihdr_apart LA -> In id (map fst (DslZlib.zt_heads t)) ->
    same_bufs (DslZlib.hd_lookup (DslZlib.zt_heads t) id) g' ->
    head_rep m' LA HA (id, g') ->
    (forall a, tfp t LA HA a -> (forall r, In r (head_ranges HA (id, g')) -> ~ (fst r <= a < fst r + snd r)) ->
               m' (wa a) = m (wa a)) ->
    (* the driver's view stays consistent (hd_put_sync's ib_sync re-establishes it; a plain hd_put changes no buffer) *)
    (forall b, In (id, b) (DslZlib.zt_ibufs t) ->
       (forall l, gzh_extra g' = Some l -> DslZlib.ib_extra b = Some l)
       /\ (forall l, gzh_name g' = Some l -> DslZlib.ib_name b = Some l)
       /\ (forall l, gzh_comment g' = Some l -> DslZlib.ib_comm b = Some l)) ->
    trep m' (DslZlib.zt_set_heads t (DslZlib.hd_update (DslZlib.zt_heads t) id g')) LA HA.

(** *** r2 (              , arm 20): inflate's header write-back, hd_put_sync = hd_put + the view re-sync. inflate may
    CLEAR a buffer (g' None where g was Some) but never creates one; a kept buffer keeps its length.        's bufs_kept
    (ZtHrepU), restated here so the law does not depend on ZtHrepU. A cleared buffer leaves head_ranges (id, g') but stays
    in the footprint through the view (ZtRepU r3), so the frame keeps its bytes. *)
Definition buf_kept (o o' : option (list Z)) : Prop :=
  match o' with None => True | Some l' => exists l, o = Some l /\ length l' = length l end.
Definition bufs_kept (g g' : gz_header) : Prop :=
  buf_kept (gzh_extra g) (gzh_extra g') /\ buf_kept (gzh_name g) (gzh_name g') /\ buf_kept (gzh_comment g) (gzh_comment g')
  (* the caps ihdr_rep copies (inflate never changes them) *)
  /\ gzh_extra_max g' = gzh_extra_max g /\ gzh_name_max g' = gzh_name_max g /\ gzh_comm_max g' = gzh_comm_max g.
(** the model's hd_put_sync (ZArmsGen) on the table *)
Definition put_sync (t : DslZlib.zt) (id : Z) (g' : gz_header) : DslZlib.zt :=
  let t1 := DslZlib.zt_set_heads t (DslZlib.hd_update (DslZlib.zt_heads t) id g') in
  DslZlib.zt_set_ibufs t1
    (DslZlib.ib_update (DslZlib.zt_ibufs t1) id (DslZlib.ib_sync (DslZlib.ib_lookup (DslZlib.zt_ibufs t1) id) g')).
Definition TREP_HEAD_PUT_SYNC : Prop :=
  forall (m m' : mem) t LA HA id g', trep m t LA HA -> ihdr_apart LA -> In id (map fst (DslZlib.zt_heads t)) ->
    (* the header ihdr names has a view (op_inf_header files the view, then sets ihdr); any other header may lack one:
       then hd_put_sync files a fresh view equal to g', and a buffer cleared there simply leaves the footprint *)
    (DslZlib.zt_ihdr t = id -> In id (map fst (DslZlib.zt_ibufs t))) ->
    bufs_kept (DslZlib.hd_lookup (DslZlib.zt_heads t) id) g' ->
    head_rep m' LA HA (id, g') ->
    (forall a, tfp t LA HA a -> (forall r, In r (head_ranges HA (id, g')) -> ~ (fst r <= a < fst r + snd r)) ->
               m' (wa a) = m (wa a)) ->
    trep m' (put_sync t id g') LA HA.

(** r3 (              , ser_gzhead; statement only, additive, not yet in the record): a filed header is represented, so
    its struct cells and buffer bytes can be read (the projection of trep's Forall head_rep through NoDup) *)
Definition TREP_HEAD_READ : Prop :=
  forall (m : mem) t LA HA id, trep m t LA HA -> In id (map fst (DslZlib.zt_heads t)) ->
    head_rep m LA HA (id, DslZlib.hd_lookup (DslZlib.zt_heads t) id).

Record ztlawsU : Prop := mkZtLawsU {
  ztl_win_get : TREP_WIN_GET; ztl_win_set : TREP_WIN_SET; ztl_win_tfp : TREP_WIN_TFP;
  ztl_set_ihdr : TREP_SET_IHDR; ztl_new_head : TREP_NEW_HEAD; ztl_ibuf_put : TREP_IBUF_PUT;
  ztl_head_put : TREP_HEAD_PUT; ztl_gz : TREP_GZ_r2;
  ztl_head_put_sync : TREP_HEAD_PUT_SYNC   (* r2 *)
}.
