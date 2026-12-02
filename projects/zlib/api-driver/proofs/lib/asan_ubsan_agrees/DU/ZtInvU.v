(*              (Part D, M4,           ): the MODEL invariants that the trep laws' premises draw on (ZtLawsU's
   TREP_NEW_HEAD freshness, ZtRepU's TREP_GZ_r2 NUL premise), stated once as predicates over the D-state, so every
   walker cites the same names. Statement level, no proofs. They relate the slots (d_h) and the tables (d_t) and one
   mentions zt_next_hid, which trep may not (LibRepU.trep_t), so their home is the library invariant the arms carry
   (librepUx, or libinvD); unit-d decides where in its LibRepU revision and proves preservation.
   Why each holds: header ids come from zt_next_hid (from 1, incremented by zt_new_head); a driver view (ib_put) is
   only filed for a header just created (op_inf_header); a deflate stream's gzhead is set only by deflateSetHeader with
   an OP_DEF_HEADER id (whose name / comment are dsl_cstr = bytes ++ [0]) and copied by deflateCopy; inflate rewrites
   only the header its own state names (is_head), always an OP_INF_HEADER id.
   r2 (          ): + INF_HEAD_IDS (       's text, LuNewHeadU       ), the inflate twin of DEF_GZHEAD_NUL's id part:
   a new header's id cannot be a live inflate stream's header id, so LU_NEW_HEAD keeps every stream's srep; + IHDR_VIEW
   (              ). Laid only with the M4 r3 batch, together with        's re-issued LuNewHeadU (which destructs ztinv).
   r3 (          , unit-d's LibRepU rev3b,             's              ): + INF_HEAD_FIT, DEF_GZHEAD_XLEN, HEAD_ROLES
   (the header-buffer facts the serializers need; HEAD_ROLES stated by the driver view), appended last.
   r4 (       ,           ,             's               (B) for GD_WHAVE32): + INF_CAR, appended last: every inflate
   stream's state keeps pc-inflate's carrier InflateCarDef.CAR between dsl API calls. librep reads a slot's zt_slot_ok
   back from ztinv (LibRepU.ztinv_slot), so the carrier rides here.
   r6 (          ,       's inflateBack window;             's        /        /        rulings): + WIN_BYTES,
   appended last: the library's window (zt_win) has its 32 KiB length and every entry is a byte. Only OP_INF_BACK
   writes it (zt_set_win with inflateBack's ibr_win, whose post gives both); zt_init's is arr_make SC_WIN 0.
   r7 (            , E15 M4,             's              ,                   ): + DEF_HDRP, appended last: every
   deflate stream's gzip header progress lies inside the record its gzhead names (DeflateHdrpDef.HDRP), a gzip
   stream's handle records a gzip windowBits, and a gzip stream whose handle has no DEF_USED is at INIT or GZIP.
   The per-slot form [def_hdr_ok] is what LibRepU's zt_slot_ok reads back.
   r8 (       ,             's               on                       ): def_hdr_ok's third conjunct drops its
   `ds_wrap ds = 2 ->` premise: a stream whose handle has no DEF_USED is at INIT or GZIP at EVERY wrap. Arm 9's
   non-reset branch reads it for Prime's r17 status premise. It holds for every wrap: deflateResetKeep sets GZIP_STATE
   when wrap = 2 and INIT_STATE otherwise; only deflate() leaves INIT / GZIP (deflateParams calls deflate(Z_BLOCK)
   only after a deflate() since the last reset), and every arm that calls deflate() stores DEF_USED; deflateCopy copies
   status and n together; the other calls keep status. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface GzHeader DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require DState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zi Require ZiHdKept.   (* r3: hfit *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require InflateCarDef.   (* r4: CAR *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require InflateCarReq.   (* r9 (zlib 1.4): CARq *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require DeflateHdrpDef.   (* r7: HDRP (lia-neutral) *)
Import ListNotations.
Open Scope Z_scope.

(** r7: one deflate slot's header facts, from the handle's n and the table: HDRP for the record its gzhead names; a
    gzip stream's n records a gzip windowBits (op_def_new sets n's low byte, op_def_copy copies it, and the trailer
    and deflateReset only flip wrap's sign); a stream without DEF_USED is at INIT or GZIP (r8: at every wrap), so
    op_def_header's `DEF_USED && WB_OF(n) > 15` reset re-establishes HDRP for a new record, and arm 9's non-reset
    branch has Prime's status premise. Spelled as ZdHdrpApiU.DEFF. *)
Definition def_hdr_ok (t : DslZlib.zt) (n : Z) (ds : deflate_state) : Prop :=
  DeflateHdrpDef.HDRP (DslZlib.hd_lookup (DslZlib.zt_heads t) (ds_gzhead ds)) ds
  /\ (Z.abs (ds_wrap ds) = 2 -> 15 < DslZlib.WB_OF n)
  /\ (Z.land n DslZlib.DEF_USED = 0 -> ds_status ds = INIT_STATE \/ ds_status ds = GZIP_STATE).   (* r8: every wrap *)

Section ZtInv.
  Context {bptr : Type}.
  #[local] Notation DSt := (DState.dstate bptr DslZlib.zt DslZlib.zobj).

  (** header ids are positive and below the next id *)
  Definition HDR_IDS_FRESH (d : DSt) : Prop :=
    Forall (fun e : Z * gz_header => 0 < fst e < DslZlib.zt_next_hid (DState.d_t d)) (DslZlib.zt_heads (DState.d_t d))
    /\ 1 <= DslZlib.zt_next_hid (DState.d_t d).

  (** a driver view exists only for a known header *)
  Definition IBUF_IDS (d : DSt) : Prop :=
    forall id b, In (id, b) (DslZlib.zt_ibufs (DState.d_t d)) -> In id (map fst (DslZlib.zt_heads (DState.d_t d))).

  (** a header with NUL-terminated name and comment (dsl_cstr's shape) *)
  Definition hdr_nul (g : gz_header) : Prop :=
    (forall l, gzh_name g = Some l -> In 0 l) /\ (forall l, gzh_comment g = Some l -> In 0 l).

  (** every deflate stream's gzhead is 0 or a known header with NUL-terminated strings *)
  Definition DEF_GZHEAD_NUL (d : DSt) : Prop :=
    forall e z ds, In e (DState.d_h d) -> DslState.h_p e = Some (DslZlib.ZO_def z ds) ->
      ds_gzhead ds = 0
      \/ (In (ds_gzhead ds) (map fst (DslZlib.zt_heads (DState.d_t d)))
          /\ hdr_nul (DslZlib.hd_lookup (DslZlib.zt_heads (DState.d_t d)) (ds_gzhead ds))).

  (** r2: every inflate stream's header id is 0 or a known header (       , arms 8 / 18) *)
  Definition INF_HEAD_IDS (d : DSt) : Prop :=
    forall e z st, In e (DState.d_h d) -> DslState.h_p e = Some (DslZlib.ZO_inf z st) ->
      is_head st = 0 \/ In (is_head st) (map fst (DslZlib.zt_heads (DState.d_t d))).

  (** r2 (              ): the header ihdr names has a driver view (op_inf_header files ib_put before zt_set_ihdr; no view
      is ever removed). TREP_HEAD_PUT_SYNC's view premise comes from it. *)
  Definition IHDR_VIEW (d : DSt) : Prop :=
    DslZlib.zt_ihdr (DState.d_t d) <> 0 -> In (DslZlib.zt_ihdr (DState.d_t d)) (map fst (DslZlib.zt_ibufs (DState.d_t d))).

  (** r3 (            's              , unit-d's rev3b text): the header-buffer facts the serializers need *)
  (** an inflate stream's head fits its buffers: each present buffer is at least its cap long, with a positive cap
      (op_inf_header files repeatN cap; inflateGetHeader only sets done; inflate keeps lengths and caps) *)
  Definition INF_HEAD_FIT (d : DSt) : Prop :=
    forall e z st, In e (DState.d_h d) -> DslState.h_p e = Some (DslZlib.ZO_inf z st) -> is_head st <> 0 ->
      ZiHdKept.hfit (DslZlib.hd_lookup (DslZlib.zt_heads (DState.d_t d)) (is_head st)).

  (** a deflate stream's header has its extra_len inside its extra buffer (op_def_header sets extra_len = the buffer's
      length; K_DEF reads extra_len bytes) *)
  Definition hdr_xlen (g : gz_header) : Prop :=
    forall l, gzh_extra g = Some l -> Z.land (gzh_extra_len g) 65535 <= zlength l.
  Definition DEF_GZHEAD_XLEN (d : DSt) : Prop :=
    forall e z ds, In e (DState.d_h d) -> DslState.h_p e = Some (DslZlib.ZO_def z ds) -> ds_gzhead ds <> 0 ->
      hdr_xlen (DslZlib.hd_lookup (DslZlib.zt_heads (DState.d_t d)) (ds_gzhead ds)).

  (** no id is both a deflate stream's gzhead and an inflate stream's head, stated by the driver view: an inflate
      stream's head has a view (op_inf_header files ib_put before inflateGetHeader), a deflate stream's gzhead has none
      (op_def_header files no view; hd_put_sync rewrites only an inflate head's view) *)
  Definition HEAD_ROLES (d : DSt) : Prop :=
    (forall e z ds, In e (DState.d_h d) -> DslState.h_p e = Some (DslZlib.ZO_def z ds) ->
       ~ In (ds_gzhead ds) (map fst (DslZlib.zt_ibufs (DState.d_t d))))
    /\ (forall e z st, In e (DState.d_h d) -> DslState.h_p e = Some (DslZlib.ZO_inf z st) ->
       is_head st = 0 \/ In (is_head st) (map fst (DslZlib.zt_ibufs (DState.d_t d)))).

  (** r4: every inflate stream's state keeps the inflate carrier (UIc on the head-erased state, WCL, wbits <= 15, WLOW;
      pc-inflate's per-API lemmas InflateCarrier.car_* keep it). It gives inflateGetDictionary whave <= 32768 *)
  (** r9 (      , zlib 1.4, board        way (A)): ... and the requested pair's carrier InflateCarReq.CARq beside it
      (1.4's inflateReset restores wbits / wrap from (reqwrap, reqbits); DU/ZtKeepQ's lemmas keep it) *)
  Definition INF_CAR (d : DSt) : Prop :=
    forall e z st, In e (DState.d_h d) -> DslState.h_p e = Some (DslZlib.ZO_inf z st) ->
      InflateCarDef.CAR st /\ InflateCarReq.CARq st /\ InflateCarReq.CARw st.   (* + CARw (board       ): wrap tied to reqwrap *)

  (** r6 (      's inflateBack window): the library's window has its 32 KiB length and every entry is a byte; only
      OP_INF_BACK writes it (zt_set_win with inflateBack's ibr_win, whose post gives both) *)
  Definition WIN_BYTES (d : DSt) : Prop :=
    arr_len (DslZlib.zt_win (DState.d_t d)) = Z.of_N DslZlib.SC_WIN
    /\ (forall j, 0 <= arr_get (DslZlib.zt_win (DState.d_t d)) j < 256).

  (** r7: every deflate stream's slot has its header facts (def_hdr_ok) *)
  Definition DEF_HDRP (d : DSt) : Prop :=
    forall e z ds, In e (DState.d_h d) -> DslState.h_p e = Some (DslZlib.ZO_def z ds) ->
      def_hdr_ok (DState.d_t d) (DslState.h_n e) ds.

  Definition ztinv (d : DSt) : Prop :=
    HDR_IDS_FRESH d /\ IBUF_IDS d /\ DEF_GZHEAD_NUL d /\ INF_HEAD_IDS d /\ IHDR_VIEW d
    /\ INF_HEAD_FIT d /\ DEF_GZHEAD_XLEN d /\ HEAD_ROLES d /\ INF_CAR d
    /\ WIN_BYTES d /\ DEF_HDRP d.
End ZtInv.
