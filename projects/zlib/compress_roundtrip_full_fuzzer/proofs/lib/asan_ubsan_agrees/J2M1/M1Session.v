(** * J2M1.M1Session — J2-M1's session invariant, DRAFT r0, and the composition that turns it into [M1_face]
      (            ,           , for        , who reviews it and proves M1; shared with M2 and g-residue's M3)

    THE DRIVER is g-residue's [RtSession] (        ,       ), used as is: [rt_op] / [rt_run] / [rt_fed], the faces
    [rt_sess_face] / [M1_face].  One session layer for M1, M2 and M3.

    1. PROVED here: [sess_face].  For any [ok] and any state predicates [inv] / [ended] (per wbits, with the bytes fed
       so far), three obligations give [rt_sess_face ok]:
       - [sess_start]: the state [defl_new] returns is in [inv] with nothing fed;
       - [sess_keep]: every allowed operation keeps [inv] (fed grows by the call's [extra]), and a call that returns
         Z_STREAM_END leaves an [ended] state;
       - [sess_end]: an [ended] state's output decodes to the bytes fed (the cap as in the face).
    2. DRAFT (statements only): M1's [m1_inv] and [m1_ended], in the one-call emitter's vocabulary (SwInv's [DsInv],
       SwEv's [FlushEv] / [EvOk], SwStep's [EvTile], SwWin's [CkInv]).  A session state is one of:
       - [m1_init]: deflateInit2 done, no call yet;
       - [m1_open]: the header is out, every flushed block is an event (none final), the open block is [DsInv]'s;
       - [m1_closing]: FINISH_STATE before the trailer (finish_started: the final block is out, maybe not drained);
       - [m1_fin]: the trailer is written, the stream (output plus queue) is framed, wrap negated;
       - [m1_dead]: bytes fed after Z_FINISH started; every later call fails, so the face's last code is never
         Z_STREAM_END from here.
       [m1_ended] = [m1_fin] with the queue drained (RT answers Z_STREAM_END only then).
    3. Against M4 (              's IRelCall /             's IRelCallR2): [m1_inv] is RT-only.  S5's run reaches it
       through M4's relation, whose RT side is [mt_inv \/ fin_inv]: [m1_open] / [m1_closing] states are mt_inv's,
       [m1_fin] states are fin_inv's (wrap -1, FINISH_STATE, no lookahead).
    4. For g-residue's M3 (       item 3(d)): nothing pins the level or the strategy.  [DsInv] is taken at the
       state's own [d_cfg], each event at its         's, and [dg_frame] keeps the window geometry.
    5. AMENDMENT r1 (       ,           , found proving [M1_end]; the r0 text could not give it):
       - [sess_end] (and RtSession's [rt_sess_face] r1) take [zlen (zs_out ..) <= 4294967290]: the stream fits one
         call's [avail_in], as in every one-         .  The inflate walk's entry (GtInfTotal.reach_entry_fresh) needs
         it, and no invariant can give it (a flush pair with no input writes an empty stored block each time).
       - [m1_framed] carries the STRICT body decode ([m1_body_strict]: Gap7Strict's machine-accept decoder, the pad
         under 8 bits), not [BodyDecodesTo].  The declarative decoder accepts some dynamic headers the machine
         rejects, so [BodyDecodesTo] alone does not make the pump succeed; the one-call pumps take the same strict
         row from their emitter (ZREmitDecode.*_body_strict_holds).  It implies [BodyDecodesTo]
         ([m1_body_strict_decl]).
       - [m1_hdr_ok] / [m1_framed], gzip arm: [xfl] is 0, 2 or 4 (Deflate.gzip_header's three values), so the
         header is [zr_gzip_header lv] at a level ([m1_xfl_lv]) and g-residue's RtGzEntry / RtGzFace apply.
    6. AMENDMENT r2 (       ,           , for the keep):
       - per configuration class ([rt_sess_face_cls], [sess_face_cls], [rt_sess_face_split]): M1's start and keep are
         class SF0's ([m1_sf0_b]: a compressing level, the default strategy, the slow and fast walks).  The rest
         (level 0, strategies 1-4) is [M1_face_rest], for its own seats;
       - [m1_evs_ok] carries what M1Fold decodes each event by (level > 0, ZR_SpanGuard, ZR_DynEntry);
       - [m1_init] / [m1_open] carry [m1_cfg_ok]; [m1_open] also the function's side invariant ([m1_side]);
         [m1_fin] carries [bw_valid = 0].
    7. AMENDMENT r3 (       ,           ): [bwo_eq] is stated by what a drain keeps (the bit stream, wf, bytes), since
       the drain's [_tr_flush_bits] can move a byte out of [bi_buf]; r2's [bw_valid < 8] on [m1_open] is dropped,
       and [m1_closing] carries [bw_valid = 0] instead (the final block's windup; drains keep it).
    8. AMENDMENT r4 (       ,           ): [m1_hdr_ok]'s zlib arm says its two bytes are bytes, and [m1_closing]
       carries the input bytes; the fold reads both.
    9. AMENDMENT r5 (       ,           ): [m1_init] carries [dg_w_bits = 15] (the zlib header's CINFO) and the
       function's side invariant at the reset state (the first call's walk starts from it).
   10. AMENDMENT r6 (       ,           ,            strategies Z_FILTERED / Z_FIXED): class SF0 is WIDENED to the
       strategies {0, Z_FILTERED, Z_FIXED} ([m1_strat_ok]), the configurations the slow and fast walks run at: the
       fast walk never reads the strategy, the slow walk reads it only at its trip's Z_FILTERED test (SwStep's
       [ds_step_finish_s] holds at every strategy), Z_FIXED only picks the static trees at a flush (EvOk's flush arm
       covers it), and the headers stay [m1_hdr_ok] (XFL 0, 2 or 4).  [m1_cfg_ok] takes [m1_strat_ok] in place of
       [dg_strategy = 0]; [m1_sf0_b] takes the three; the names stay.  [M1_face_rest] is level 0 and strategies
       Z_HUFFMAN_ONLY / Z_RLE. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.PngModel
  Require Import Base Checksum Chunk ZBitsOut BwStream Trees Deflate DeflateParams.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZRepro OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.DeclIface OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwWin OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwTally OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwInv OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwEv OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwStep OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.RtSession.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZRTreeState OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.DfArm OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZREmitBody.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.PngModel Require Bits DeflateSpec.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees Require Gap7Strict.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2 Require J1Frame.
Import ListNotations.
Import SymbolIdDeclIface.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

(* ========================================================================== *)
(** ** 1. The composition (PROVED)                                             *)
(* ========================================================================== *)

Definition op_fed (o : rt_op) : list Z :=
  match o with RtCall extra _ _ => extra | RtParams _ _ => [] end.

Lemma rt_fed_cons : forall o os, rt_fed (o :: os) = op_fed o ++ rt_fed os.
Proof. intros [extra ao f|l st] os; reflexivity. Qed.

(** r2: [rt_sess_face] for the sessions whose configuration has [cls level strategy = b]; the two classes of a
    boolean [cls] give the whole face ([rt_sess_face_split]). *)
Definition rt_sess_face_cls (cls : Z -> Z -> bool) (b : bool) (ok : rt_op -> Prop) : Prop :=
  forall (level wbits strategy : Z) (t0 : DSt) (ops : list rt_op) (codes : list Z) (t : DSt),
    cls level strategy = b ->
    (wbits = 15 \/ wbits = 31) ->
    defl_new level Z_DEFLATED wbits 8 strategy = Some t0 ->
    Forall ok ops ->
    rt_run ops t0 = Some (codes, t) ->
    last codes Z_OK = Z_STREAM_END ->
    zlen (rt_fed ops) < ZR_MAX_INPUT ->
    zlen (zs_out (d_strm t)) <= 4294967290 ->
    zr_inflate Z_NO_FLUSH wbits (zlen (rt_fed ops)) (zs_out (d_strm t)) = Some (rt_fed ops).

Lemma rt_sess_face_split : forall cls ok,
  rt_sess_face_cls cls true ok -> rt_sess_face_cls cls false ok -> rt_sess_face ok.
Proof.
  intros cls ok H1 H2 level wbits strategy t0 ops codes t Hw Hnew Hok Hrun Hlast Hcap Hout.
  destruct (cls level strategy) eqn:E.
  - exact (H1 level wbits strategy t0 ops codes t E Hw Hnew Hok Hrun Hlast Hcap Hout).
  - exact (H2 level wbits strategy t0 ops codes t E Hw Hnew Hok Hrun Hlast Hcap Hout).
Qed.

Section Compose.
  Variable ok : rt_op -> Prop.
  Variable inv ended : Z -> DSt -> list Z -> Prop.   (* wbits, state, bytes fed so far *)

  Definition sess_start : Prop :=
    forall level wbits strategy t0, (wbits = 15 \/ wbits = 31) ->
      defl_new level Z_DEFLATED wbits 8 strategy = Some t0 -> inv wbits t0 [].

  Definition sess_keep : Prop :=
    forall wbits t fed o c t1, inv wbits t fed -> ok o -> rt_op_step o t = DfRet c t1 ->
      inv wbits t1 (fed ++ op_fed o) /\ (c = Z_STREAM_END -> ended wbits t1 (fed ++ op_fed o)).

  (* D1 r7: at gzio's two framings only, the windows [zr_inflate] decodes; the invariants run at every window *)
  Definition sess_end : Prop :=
    forall wbits t fed, (wbits = 15 \/ wbits = 31) -> ended wbits t fed -> zlen fed < ZR_MAX_INPUT ->
      zlen (zs_out (d_strm t)) <= 4294967290 ->
      zr_inflate Z_NO_FLUSH wbits (zlen fed) (zs_out (d_strm t)) = Some fed.

  Lemma sess_run : sess_keep -> forall wbits ops t fed codes t',
    Forall ok ops -> inv wbits t fed -> rt_run ops t = Some (codes, t') ->
    inv wbits t' (fed ++ rt_fed ops)
    /\ (last codes Z_OK = Z_STREAM_END -> ended wbits t' (fed ++ rt_fed ops)).
  Proof.
    intros Hk wbits ops. induction ops as [|o os IH]; intros t fed codes t' Hok Hi Hrun.
    - cbn [rt_run] in Hrun. injection Hrun as <- <-. cbn [rt_fed]. rewrite app_nil_r.
      split; [exact Hi|]. cbn [last]. intros E. vm_compute in E. discriminate E.
    - pose proof (Forall_inv Hok) as Ho. pose proof (Forall_inv_tail Hok) as Hos.
      cbn [rt_run] in Hrun.
      destruct (rt_op_step o t) as [c t1|] eqn:E; [|discriminate Hrun].
      destruct (rt_run os t1) as [[cs t2]|] eqn:E2; [|discriminate Hrun].
      injection Hrun as <- <-.
      destruct (Hk wbits t fed o c t1 Hi Ho E) as (Hi1 & He1).
      destruct (IH t1 (fed ++ op_fed o) cs t2 Hos Hi1 E2) as (Hi2 & He2).
      rewrite rt_fed_cons, app_assoc.
      split; [exact Hi2|].
      destruct cs as [|c' cs'].
      + cbn [rt_run] in E2. destruct os as [|o2 os2].
        * cbn [rt_run] in E2. injection E2 as <-. cbn [last rt_fed]. rewrite app_nil_r. exact He1.
        * cbn [rt_run] in E2.
          destruct (rt_op_step o2 t1) as [c2 t3|]; [|discriminate E2].
          destruct (rt_run os2 t3) as [[cs3 t4]|]; discriminate E2.
      + intros Hl. apply He2. exact Hl.
  Qed.

  Theorem sess_face : sess_start -> sess_keep -> sess_end -> rt_sess_face ok.
  Proof.
    intros Hs Hk He level wbits strategy t0 ops codes t Hw Hnew Hok Hrun Hlast Hcap Hout.
    pose proof (Hs level wbits strategy t0 Hw Hnew) as I0.
    destruct (sess_run Hk wbits ops t0 [] codes t Hok I0 Hrun) as (_ & Hend).
    exact (He wbits t (rt_fed ops) Hw (Hend Hlast) Hcap Hout).
  Qed.

  (** r2: the same composition for one class of configurations ([cls level strategy = b]), so that each class can
      have its own invariant (the compression functions differ: slow / fast, stored, huff, rle). *)
  Definition sess_start_cls (cls : Z -> Z -> bool) (b : bool) : Prop :=
    forall level wbits strategy t0, cls level strategy = b -> (wbits = 15 \/ wbits = 31) ->
      defl_new level Z_DEFLATED wbits 8 strategy = Some t0 -> inv wbits t0 [].

  Theorem sess_face_cls : forall cls b, sess_start_cls cls b -> sess_keep -> sess_end -> rt_sess_face_cls cls b ok.
  Proof.
    intros cls b Hs Hk He level wbits strategy t0 ops codes t Hc Hw Hnew Hok Hrun Hlast Hcap Hout.
    pose proof (Hs level wbits strategy t0 Hc Hw Hnew) as I0.
    destruct (sess_run Hk wbits ops t0 [] codes t Hok I0 Hrun) as (_ & Hend).
    exact (He wbits t (rt_fed ops) Hw (Hend Hlast) Hcap Hout).
  Qed.
End Compose.

(* ========================================================================== *)
(** ** 2. M1's session invariant (DRAFT r2, statements only)                   *)
(* ========================================================================== *)

(** D1 r7 (mmap-port,           ): deflateInit2's windowBits in all three framings, as the harness passes them:
    zlib 8..15 (wrap 1), raw -15..-9 (wrap 0), gzip 25..31 (wrap 2).  gzio's two are zlib 15 and gzip 31
    ([m1_wb_ok_1531]); [m1_wrap] is deflateInit2's wrap for each (Chunk.defl_wrap), and [m1_w] the window it keeps
    (8 is written and used as 9, zlib only). *)
Definition m1_wb_ok (wbits : Z) : Prop := (8 <= wbits <= 15) \/ (-15 <= wbits <= -9) \/ (25 <= wbits <= 31).
Definition m1_wrap (wbits : Z) : Z := if wbits <? 0 then 0 else if 15 <? wbits then 2 else 1.
Definition m1_w (wbits : Z) : Z :=
  let w := if wbits <? 0 then - wbits else if 15 <? wbits then wbits - 16 else wbits in if w =? 8 then 9 else w.

Lemma m1_wb_ok_1531 : forall wbits, (wbits = 15 \/ wbits = 31) -> m1_wb_ok wbits.
Proof. intros wbits [-> | ->]; unfold m1_wb_ok; lia. Qed.

Lemma m1_wrap_z : forall wbits, 0 <= wbits <= 15 -> m1_wrap wbits = 1.
Proof. intros wbits H. unfold m1_wrap. destruct (Z.ltb_spec wbits 0); [lia|]. destruct (Z.ltb_spec 15 wbits); [lia|]. reflexivity. Qed.

Lemma m1_wrap_g : forall wbits, 15 < wbits -> m1_wrap wbits = 2.
Proof. intros wbits H. unfold m1_wrap. destruct (Z.ltb_spec wbits 0); [lia|]. destruct (Z.ltb_spec 15 wbits); [|lia]. reflexivity. Qed.

Lemma m1_wrap_r : forall wbits, wbits < 0 -> m1_wrap wbits = 0.
Proof. intros wbits H. unfold m1_wrap. destruct (Z.ltb_spec wbits 0); [reflexivity | lia]. Qed.

Lemma m1_wrap_nonneg : forall wbits, 0 <= m1_wrap wbits.
Proof. intros wbits. unfold m1_wrap. destruct (wbits <? 0); [lia|]. destruct (15 <? wbits); lia. Qed.

Lemma m1_wrap_pos0 : forall wbits, 0 <= wbits -> 0 < m1_wrap wbits.
Proof. intros wbits H. unfold m1_wrap. destruct (Z.ltb_spec wbits 0); [lia|]. destruct (15 <? wbits); lia. Qed.

Lemma m1_w_range : forall wbits, m1_wb_ok wbits -> 9 <= m1_w wbits <= 15.
Proof.
  intros wbits H. unfold m1_w, m1_wb_ok in *.
  destruct (Z.ltb_spec wbits 0); [|destruct (Z.ltb_spec 15 wbits)];
    match goal with |- context [if ?x =? 8 then _ else _] => destruct (Z.eqb_spec x 8) end; lia.
Qed.

(** gzip's XFL: Deflate.gzip_header writes 2 (level 9), 4 (Huffman-only / RLE, or level below 2) or 0. *)
Definition m1_xfl_ok (xfl : Z) : Prop := xfl = 0 \/ xfl = 2 \/ xfl = 4.

(** D1 r7: the zlib header at every window carries its CINFO ([m1_w wbits - 8]); raw writes no header. *)
Definition m1_hdr_ok (wbits : Z) (hdr : list Z) : Prop :=
  (0 <= wbits <= 15 /\ exists b0 b1, hdr = [b0; b1] /\ ZlibHeaderOk b0 b1 /\ 0 <= b0 < 256 /\ 0 <= b1 < 256
                          /\ Z.shiftr b0 4 + 8 = m1_w wbits)
  \/ (15 < wbits /\ exists xfl, m1_xfl_ok xfl /\ hdr = [31; 139; 8; 0; 0; 0; 0; 0; xfl; OS_CODE])
  \/ (wbits < 0 /\ hdr = []).

(** The body decodes under the MACHINE-accept decoder (Gap7Strict), and what is left is the final pad, under one
    byte.  This is what the one-call pumps take from their emitters (ZREmitDecode's strict rows). *)
Definition m1_body_strict (body fed : list Z) : Prop :=
  exists rem, Gap7Strict.dec_stream_from_strict (Bits.bytes_bits body) [] = Some (fed, rem) /\ (length rem < 8)%nat.

Lemma m1_body_strict_decl : forall body fed, m1_body_strict body fed -> BodyDecodesTo body fed.
Proof.
  intros body fed (rem & E & _). unfold BodyDecodesTo, DeflateSpec.dec_stream, DeflateSpec.dec_stream_rem.
  rewrite (Gap7Strict.dec_stream_from_strict_weaken _ _ _ _ E). reflexivity.
Qed.

(** A whole stream of [fed]: header, a body that strictly decodes to [fed], the trailer. *)
Definition m1_framed (wbits : Z) (enc fed : list Z) : Prop :=
  (0 <= wbits <= 15 /\ exists b0 b1 body ad,
        ZlibFramed enc b0 b1 body ad /\ ZlibHeaderOk b0 b1 /\ m1_body_strict body fed
        /\ TrailerMatchesPayload ad fed /\ Z.shiftr b0 4 + 8 = m1_w wbits
        (* D1b (mmap-port): J1's block check at the stream's window (J1Body's third clause) *)
        /\ J1Frame.blocks_ok_b (2 ^ m1_w wbits) (Bits.bytes_bits body) = true)
  \/ (15 < wbits /\ exists xfl body,
        m1_xfl_ok xfl
        /\ enc = [31; 139; 8; 0; 0; 0; 0; 0; xfl; OS_CODE] ++ body
              ++ zr_le32 (crc32_z zr_crc_init false 0 fed) ++ zr_le32 (zlen fed)
        /\ m1_body_strict body fed /\ J1Frame.blocks_ok_b (2 ^ m1_w wbits) (Bits.bytes_bits body) = true)
  \/ (wbits < 0 /\ m1_body_strict enc fed /\ J1Frame.blocks_ok_b (2 ^ m1_w wbits) (Bits.bytes_bits enc) = true).

(** The three XFL values are three levels' gzip headers. *)
Lemma m1_xfl_lv : forall xfl, m1_xfl_ok xfl ->
  exists lv, [31; 139; 8; 0; 0; 0; 0; 0; xfl; OS_CODE] = zr_gzip_header lv.
Proof.
  intros xfl [-> | [-> | ->]]; [exists 6 | exists 9 | exists 1]; vm_compute; reflexivity.
Qed.

(** Equal up to draining: the next call's entry [flush_pending] moves queued bits to the output, and nothing else.
    r3: stated by what it keeps (StreamPos.flush_pending_stream, ZREmitBytes.flush_pending_bytes): the bit stream
    written so far, the writer's well-formedness, and byte-ness.  r0's field equalities fail when the drain's
    [_tr_flush_bits] moves a whole byte out of [bi_buf]. *)
Definition bwo_eq (bw : BW) (out : list Z) (bw' : BW) (out' : list Z) : Prop :=
  Bits.bytes_bits out' ++ bw_stream bw' = Bits.bytes_bits out ++ bw_stream bw
  /\ (bw_wf bw -> bw_wf bw')
  /\ (Forall (fun v => 0 <= v < 256) (out ++ bw_out bw) -> Forall (fun v => 0 <= v < 256) (out' ++ bw_out bw')).

(** SwStep's [EvChain] across calls: no [avail_out] (each call brings its own room), and [bwo_eq] where EvChain has
    equalities (a call boundary drains between two events). *)
Fixpoint EvChainS (evs : list FlushEv) (bw : BW) (out : list Z) (bw' : BW) (out' : list Z) : Prop :=
  match evs with
  | [] => bwo_eq bw out bw' out'
  | ev :: r =>
      bwo_eq bw out (ts_bw (d_ts (fe_s ev))) (zs_out (d_strm (fe_s ev)))
      /\ EvChainS r (ts_bw (d_ts (flush_block_only (fe_last ev) (fe_s ev))))
                    (zs_out (d_strm (flush_block_only (fe_last ev) (fe_s ev)))) bw' out'
  end.

(** Every event is sound at its own configuration, keeps the window geometry of [g], and reads the consumed input
    [done].  r2: and what the fold decodes it by (M1Fold): a compressing level and ZREmitBody's two tree-state
    bundles. *)
Definition m1_evs_ok (wbits : Z) (g : DeflGeom) (done : list Z) (evs : list FlushEv) : Prop :=
  (* D1b (mmap-port): the configuration's window is within the stream's (deflateInit2 sets [dg_w_bits] to
     [m1_w wbits] and deflateParams keeps it), the bound J1Body's block checker reads at the fin state *)
  dg_max_dist g <= 2 ^ m1_w wbits
  /\ Forall (fun ev => EvOk (d_cfg (fe_s ev)) (m1_wrap wbits) done ev /\ dg_frame g (d_cfg (fe_s ev))
                    /\ 0 < dg_level (d_cfg (fe_s ev)) /\ ZR_SpanGuard ev /\ ZR_DynEntry (d_ts (fe_s ev))
                    (* D1b (mmap-port): D2's window clause, what J1Body's block checker reads per event *)
                    /\ Forall (WinOkTok (dg_max_dist (d_cfg (fe_s ev)))) (fe_toks ev)) evs.

(** r6: the strategies the slow and fast walks run at: the default, Z_FILTERED, Z_FIXED. *)
Definition m1_strat_ok (st : Z) : Prop := st = 0 \/ st = Z_FILTERED \/ st = Z_FIXED.

(** r2: the configurations of class SF0 (       's keep): a compressing level, (r6) a strategy of [m1_strat_ok],
    memLevel 8's symbol buffer, and the window / hash geometry the one-call walks run at. *)
Definition m1_cfg_ok (g : DeflGeom) : Prop :=
  GeomOk2 g (dg_w_bits g) (dg_hash_bits g) /\ 1 <= dg_level g <= 9 /\ m1_strat_ok (dg_strategy g)
  (* D3 (a) (mmap-port): memory level 9's symbol buffer, 3 * (2^15 - 1) (was 49149, memory level 8); the stored-span
     guard now comes from the walks' per-event span fact (M1After.ev_dec_of_sp) *)
  /\ dg_sym_end g <= 98301.

(** r6: neither Huffman-only nor RLE, so dispatch runs the configuration's own function *)
Lemma m1_strat_ok_not_hr : forall st, m1_strat_ok st -> st <> Z_HUFFMAN_ONLY /\ st <> Z_RLE.
Proof.
  intros st H. unfold m1_strat_ok, Z_FILTERED, Z_FIXED in H. unfold Z_HUFFMAN_ONLY, Z_RLE. lia.
Qed.

(** r2: the compression function's own side invariant, per function: the slow walk's [ZRSideInv], the fast walk's
    three. *)
Definition m1_side (g : DeflGeom) (toks : list Tok) (t : DSt) : Prop :=
  (cfg_func (dg_level g) = DfSlow -> ZRSideInv g toks t)
  /\ (cfg_func (dg_level g) = DfFast -> BsFloor g t /\ DfSide (d_ls t) /\ DfSnap (d_ts t))
  (* D1b (mmap-port): the pending tokens are within the window (D2), for every function *)
  /\ Forall (WinOkTok (dg_max_dist g)) toks.

Definition m1_init (wbits : Z) (t : DSt) (fed : list Z) : Prop :=
  d_status t = (if 15 <? wbits then GZIP_STATE else INIT_STATE)
  /\ d_wrap t = m1_wrap wbits
  /\ fed = [] /\ zs_in (d_strm t) = [] /\ zs_done (d_strm t) = [] /\ zs_out (d_strm t) = []
  /\ ts_bw (d_ts t) = mkBW [] 0 0
  /\ DsInv (d_cfg t) (m1_wrap wbits) 0 (fun _ => False) [] t
  /\ m1_cfg_ok (d_cfg t)
  (* r5: what the first call's header and walk read: the window bits, and the function's side invariant *)
  /\ dg_w_bits (d_cfg t) = m1_w wbits /\ m1_side (d_cfg t) [] t.

(** r2: [m1_cfg_ok] and [m1_side]. *)
Definition m1_open (wbits : Z) (t : DSt) (fed : list Z) : Prop :=
  exists hdr evs slid Ins toks,
    m1_hdr_ok wbits hdr
    /\ d_status t = BUSY_STATE /\ d_wrap t = m1_wrap wbits
    /\ m1_evs_ok wbits (d_cfg t) (zs_done (d_strm t)) evs
    /\ Forall (fun ev => fe_last ev = 0) evs
    /\ EvChainS evs (mkBW hdr 0 0) [] (ts_bw (d_ts t)) (zs_out (d_strm t))
    /\ EvTile evs 0 (slid + ls_blockstart (d_ls t))
    /\ DsInv (d_cfg t) (m1_wrap wbits) slid Ins toks t
    /\ zs_done (d_strm t) ++ zs_in (d_strm t) = fed
    /\ m1_cfg_ok (d_cfg t) /\ m1_side (d_cfg t) toks t.

Definition m1_closing (wbits : Z) (t : DSt) (fed : list Z) : Prop :=
  exists hdr evs0 evf,
    m1_hdr_ok wbits hdr
    /\ d_status t = FINISH_STATE /\ d_wrap t = m1_wrap wbits
    /\ ls_lookahead (d_ls t) = 0 /\ zs_in (d_strm t) = [] /\ zs_done (d_strm t) = fed
    /\ zs_totalin (d_strm t) = zlen fed /\ CkInv (m1_wrap wbits) (d_strm t)
    /\ m1_evs_ok wbits (d_cfg t) fed (evs0 ++ [evf])
    /\ Forall (fun ev => fe_last ev = 0) evs0 /\ fe_last evf = 1
    /\ EvChainS (evs0 ++ [evf]) (mkBW hdr 0 0) [] (ts_bw (d_ts t)) (zs_out (d_strm t))
    /\ EvTile (evs0 ++ [evf]) 0 (zlen fed)
    (* r3: the final block left the writer byte-aligned, and drains keep it so *)
    /\ bw_valid (ts_bw (d_ts t)) = 0
    (* r4: the input bytes (the open state's WinInv had them) *)
    /\ Forall (fun b => 0 <= b < 256) fed.

Definition m1_fin (wbits : Z) (t : DSt) (fed : list Z) : Prop :=
  m1_framed wbits (zs_out (d_strm t) ++ bw_out (ts_bw (d_ts t))) fed
  (* what the decoder face reads besides the frame: byte input and byte output *)
  /\ Forall (fun b => 0 <= b < 256) fed
  /\ Forall (fun b => 0 <= b < 256) (zs_out (d_strm t) ++ bw_out (ts_bw (d_ts t)))
  /\ d_status t = FINISH_STATE /\ d_wrap t = - m1_wrap wbits
  /\ ls_lookahead (d_ls t) = 0 /\ zs_in (d_strm t) = [] /\ zs_done (d_strm t) = fed
  (* r2: the writer is byte-aligned (a later drain only moves queued bytes) *)
  /\ bw_valid (ts_bw (d_ts t)) = 0.

Definition m1_dead (wbits : Z) (t : DSt) (fed : list Z) : Prop :=
  d_status t = FINISH_STATE /\ zs_in (d_strm t) <> [].

Definition m1_inv (wbits : Z) (t : DSt) (fed : list Z) : Prop :=
  m1_wb_ok wbits
  /\ (m1_init wbits t fed \/ m1_open wbits t fed \/ m1_closing wbits t fed \/ m1_fin wbits t fed
      \/ m1_dead wbits t fed).

Definition m1_ended (wbits : Z) (t : DSt) (fed : list Z) : Prop :=
  m1_fin wbits t fed /\ bw_out (ts_bw (d_ts t)) = [].

(** ** 3. M1's three obligations (       ), and the face they give

    r2: per configuration class.  Class SF0 = a compressing level (deflateInit2's -1 is 6) and (r6) the default,
    Z_FILTERED or Z_FIXED strategy: the slow and fast walks,        's part.  The rest (level 0: deflate_stored;
    strategies 2 / 3: deflate_huff, deflate_rle) is [M1_face_rest], its own seats' face. *)
Definition m1_sf0_b (level strategy : Z) : bool :=
  (1 <=? zdefl_level level) && ((strategy =? 0) || (strategy =? Z_FILTERED) || (strategy =? Z_FIXED)).

Definition M1_start : Prop := sess_start_cls m1_inv m1_sf0_b true.
Definition M1_keep : Prop := sess_keep m1_op m1_inv m1_ended.
Definition M1_end : Prop := sess_end m1_ended.

Definition M1_face_SF0 : Prop := rt_sess_face_cls m1_sf0_b true m1_op.
Definition M1_face_rest : Prop := rt_sess_face_cls m1_sf0_b false m1_op.

Theorem m1_face_of : M1_start -> M1_keep -> M1_end -> M1_face_SF0.
Proof. exact (sess_face_cls m1_op m1_inv m1_ended m1_sf0_b true). Qed.

Theorem m1_face_split : M1_face_SF0 -> M1_face_rest -> M1_face.
Proof. exact (rt_sess_face_split m1_sf0_b m1_op). Qed.
