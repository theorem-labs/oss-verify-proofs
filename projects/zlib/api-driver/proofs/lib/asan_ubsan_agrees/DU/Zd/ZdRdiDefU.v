(*              (the RDI text,           ;           item 1(a),                     design (i)): [dsk_rdi ds z], the
   model invariants a represented deflate stream carries. ZdRepU r17 appends it LAST to srep_def_hz's model facts
   (after dsk_sym), and ZdRepP r17 does the same, so the existing `(_ & (CHK & _) & _)` patterns stay valid. The UBSan
   top's ZD2 / C1 binders are its projections:
   - dwf, and DI at gzhead 0 (MI0); DIG with a header, and wrap 2 unless FINISH (MIG);
   - HWI (DeflateDeqLz);
   - DADLER2 of the stream's adler, canonical on wrap 1 (ADLER_SD);
   - BS_ROOM: strstart - block_start <= 2^61 (BS_ROOM_SD);
   - LF2: while no deflate() has run since the last reset (last_flush = -2), block_start = strstart, there is no
     pending match, and the match and prev lengths are MIN_MATCH - 1. deflateParams switches func WITHOUT its Z_BLOCK
     flush exactly then, and the switch keeps DI with these facts (coverage, di_maslow, di_fast / fastpl, slow1).
     Init / Reset (lm_init) and SetDictionary set them; deflate() sets last_flush to its flush before it writes anything;
     no other call writes these fields.
   block_start >= -2^63 and bi_valid < 8 in the header states are dsk_legal's (r16), so they are not repeated here.
   BYX belongs to trep (ZtRepU). Model-level, image free.
   r1 (      ): the same statement, but DIG (ZdDeflInvGU) and DADLER2 (DeflInvCore) are restated here word for word as
   [r_DIG] / [r_dadler2], so they are convertible with the originals. Requiring those two files made every importer of
   ZdRepU load DeflInvCore's closure, whose files redefine lia's zify hooks globally; that broke lia in files below
   ZdRepU (env52 build r17a: ZiUpdU's land_signed32, the H_serk* tactics).
   r2 (      ,        's model runs +           rulings):
   - dwf only at gzhead 0 (       's BUG #2: dwf reads df_gzhead = 0);
   - the header conjunct adds |wrap| = 2 (wrap = 2 or -2): DADLER2's canon clause is vacuous with a record, and every
     call keeps it (SetHeader asks wrap = 2, ResetKeep makes wrap positive, deflate() keeps |wrap|);
   - BS_ROOM is gone: strstart - block_start has no per-stream bound across [non-full ResetKeep; small push] cycles
     (                                  ). It is the DSL-level budget now (                 2);
   - LF2 is LF2'' (                0 of 1,792 programs break it; LF2' with ml = MIN_MATCH - 1 broke in 104): when
     last_flush = -2 and D2's guard holds (strstart = block_start, lookahead = 0), no match is pending, the match length
     is below MIN_MATCH, and prev_length is 0 or MIN_MATCH - 1.
   - The coverage clause is DI's own; part A (       ) weakens it. No state field marks a stream whose coverage a
     ResetKeep broke (                        ), so the weakening is to DI itself, and the text here does not change
     for it.
   r3 (      ,               ,          ,                            ): LF2'' becomes LZ0s ([r_lz0s], one conjunct
   at the same place). LF2'' read only last_flush = -2 states, but deflateResetKeep sets last_flush := -2 and keeps
   strstart, block_start, lookahead and the lazy fields, so its post needs the fact at every state (LZ0). LZ0 alone
   does not survive deflate() (deflate_stored / huff keep prev_length while block_start reaches strstart; slow's first
   iteration copies match_length into prev_length), hence the two range clauses and the off-class clause. [lz0s_lf2]
   gives LF2'' back. *)
From Stdlib Require Import ZArith Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState DeflateSetters.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require RefDeflateRel DeflateInv DeflateDeqLz AdlerModel.
Local Open Scope Z_scope.

(** ZdDeflInvGU's DIG, word for word: the header-state normalization [r_hn] (no record, a header status read as BUSY,
    the bits cleared where [r_hz] holds) and FG's state premise *)
Definition r_hst (st : Z) : Z :=
  if (st =? EXTRA_STATE) || (st =? NAME_STATE) || (st =? COMMENT_STATE) || (st =? HCRC_STATE) then BUSY_STATE else st.
Definition r_sg (v g : Z) (s : deflate_state) : deflate_state := set_gzhead (set_status s v) g.
Definition r_zb (s : deflate_state) : deflate_state := set_bi_valid (set_bi_buf s 0) 0.
Definition r_hdr4 (st : Z) : bool := (st =? EXTRA_STATE) || (st =? NAME_STATE) || (st =? COMMENT_STATE) || (st =? HCRC_STATE).
Definition r_hz (s : deflate_state) : bool :=
  r_hdr4 (ds_status s)
  || (negb (ds_pending s =? 0) && (ds_bi_valid s <? 8) && negb ((ds_status s =? INIT_STATE) || (ds_status s =? GZIP_STATE))).
Definition r_hs (s : deflate_state) : deflate_state := r_sg (r_hst (ds_status s)) 0 s.
Definition r_hn (s : deflate_state) : deflate_state := if r_hz s then r_zb (r_hs s) else r_hs s.
Definition r_DIG (s : deflate_state) : Prop :=
  DeflateInv.DI (r_hn s) /\ 0 <= ds_bi_valid s <= 16 /\ 0 <= ds_bi_buf s < 2 ^ 16
  /\ (r_hdr4 (ds_status s) = true -> ds_bi_valid s < 8 /\ ds_sym_next s = 0 /\ ds_wrap s = 2)
  /\ (ds_status s = GZIP_STATE -> ds_bi_valid s < 8).

(** DeflInvCore's DADLER2, word for word *)
Definition r_dadler2 (wrap a : Z) : Prop := 0 <= a < 2 ^ 32 /\ (wrap = 1 -> AdlerModel.adler_canon a).

(** r3: the lazy-match fields (LZ0s). match_length and prev_length are never 1; with no lookahead, or off the slow
    class, both are below MIN_MATCH; a pending match sits past block_start; a prev_length of a match is below the
    match_length that superseded it (slow's lazy step) *)
Definition r_slowlz (ds : deflate_state) : Prop := 4 <= ds_level ds /\ DeflateInv.lz_strat ds.
Definition r_lz0s (ds : deflate_state) : Prop :=
  (ds_match_length ds = 0 \/ 2 <= ds_match_length ds)
  /\ (ds_prev_length ds = 0 \/ 2 <= ds_prev_length ds)
  /\ (ds_lookahead ds = 0 \/ ~ r_slowlz ds -> ds_match_length ds < MIN_MATCH /\ ds_prev_length ds < MIN_MATCH)
  /\ (ds_match_available ds <> 0 -> ds_block_start ds < ds_strstart ds)
  /\ (MIN_MATCH <= ds_prev_length ds -> ds_prev_length ds < ds_match_length ds).

Definition dsk_rdi (ds : deflate_state) (z : zstrm) : Prop :=
  (ds_gzhead ds = 0 -> RefDeflateRel.dwf ds)
  /\ (ds_gzhead ds = 0 -> DeflateInv.DI ds)
  /\ (ds_gzhead ds <> 0 -> r_DIG ds /\ (ds_status ds <> FINISH_STATE -> ds_wrap ds = 2)
                           /\ (ds_wrap ds = 2 \/ ds_wrap ds = -2))
  /\ DeflateDeqLz.HWI ds
  /\ r_dadler2 (ds_wrap ds) (zs_adler z)
  /\ r_lz0s ds.

(** r3: LZ0s implies LF2'' (the Params switch's reading) *)
Lemma lz0s_lf2 : forall ds, r_lz0s ds ->
  ds_last_flush ds = -2 -> ds_strstart ds = ds_block_start ds -> ds_lookahead ds = 0 ->
  ds_match_available ds = 0 /\ ds_match_length ds < MIN_MATCH
  /\ (ds_prev_length ds = 0 \/ ds_prev_length ds = MIN_MATCH - 1).
Proof.
  intros ds (ML & PL & LA & MA & PM) _ SS L0. unfold MIN_MATCH in *.
  destruct (LA (or_introl L0)) as (ML3 & PL3).
  split; [destruct (Z.eq_dec (ds_match_available ds) 0) as [E|E]; [exact E| specialize (MA E); lia]|].
  split; [exact ML3|]. lia.
Qed.
