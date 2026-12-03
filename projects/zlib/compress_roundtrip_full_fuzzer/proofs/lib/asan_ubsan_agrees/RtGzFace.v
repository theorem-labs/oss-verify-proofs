(** * RtGzFace — the gzip inflater face at EVERY level's header, and [zr_inflate_fun] (J2-G1, g-residue,           ).

    The zlib-rt campaign's gzip inflater face [ZRepro_Inflater_gzip = ZR_InflaterConsumes 31 (ZR_FramedGzip 9)] is
    pinned to the level-9 header, but only the header walk reads it, and that walk is level-independent
    (RtGzEntry).  This file is ZrGzipAsm's assembly and Q6GzipFace's reduction with [zr_gzip_header 9] generalised
    to [zr_gzip_header lv], and Q6FaceFinal's discharge of the two leg Props, giving

      [rtgz_face_final : forall lv, ZR_InflaterConsumes 31 (ZR_FramedGzip lv)].

    The core [rtgz_core_final] has NO premise tying the output capacity to the payload: ANY successful one-call
    inflate (at any [0 <= cap <= 2^32 - 1]) of a frame-shaped stream answers the declarative decode of its body.
    That is the function-ness                asked for (      ): [zr_inflate_any_cap] (an encoder-framed stream
    decodes to its payload at every capacity that succeeds, under Z_NO_FLUSH or Z_FINISH) and [zr_inflate_fun] (two
    successful decodes of the same stream agree).

    TRUST BOUNDARY: pure Gallina, image-independent. *)

From Stdlib Require Import ZArith List Lia Bool.
Import ListNotations.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.PngModel Require Import
  Base Checksum Chunk Bits BwStream ZBitsIn Huff DeflateSpec
  InflateFast Inflate Deflate Codec.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.DeclIface OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZRepro OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZReproQ6A OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZReproL0C OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZReproL0E OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZReproL0F OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZReproQ6I OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Q6AsmSupport OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Q6GzipEntry OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Q6GzipTail OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Q6ZlibEntry OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Q6HuffResidue OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZReproQ6W OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Q6DecSplit OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZrGzipAsm OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.GtHuffFixed OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Composite OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.RtGzEntry.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W2Stream.
Import SymbolIdDeclIface.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Local Open Scope Z_scope.

(* ==========================================================================
   1.  ZrGzipAsm's assembly at the level-[lv] header (its three Section
       hypotheses verbatim; header spellings generalised).
   ========================================================================== *)

Section RtGzipAsm.

Variable lv : Z.

Hypothesis rtgz_body_walk_flags : forall c q,
  zr_cflush_ok c ->
  zr_body_entry q ->
  h_mode (s_hdr (q_st q)) = M_TYPE ->
  (exists k q' out,
     inf_iter k c q = Some q'
     /\ dec_stream_from (br_stream (q_br q))
          (ob_slice (q_ob q) 0 (o_put (q_ob q)))
        = Some (out, br_stream (q_br q'))
     /\ ob_slice (q_ob q') 0 (o_put (q_ob q')) = out
     /\ br_wf (q_br q')
     /\ 0 <= o_put (q_ob q')
     /\ 0 <= o_left (q_ob q')
     /\ o_put (q_ob q') + o_left (q_ob q')
        = o_put (q_ob q) + o_left (q_ob q)
     /\ h_mode (s_hdr (q_st q')) = M_TYPE
     /\ h_last (s_hdr (q_st q')) <> 0
     /\ q_ret q' = q_ret q /\ q_in q' = q_in q /\ q_out q' = q_out q
     /\ h_wrap (s_hdr (q_st q')) = h_wrap (s_hdr (q_st q))
     /\ h_flags (s_hdr (q_st q')) = h_flags (s_hdr (q_st q))
     /\ h_check (s_hdr (q_st q')) = h_check (s_hdr (q_st q))
     /\ h_total (s_hdr (q_st q')) = h_total (s_hdr (q_st q))
     /\ w_wsize (s_win (q_st q')) = w_wsize (s_win (q_st q))
     /\ w_whave (s_win (q_st q')) = w_whave (s_win (q_st q))
     /\ t_sane (s_tab (q_st q')) = t_sane (s_tab (q_st q))
     /\ W2Stream.br_haligned (q_br q')
     /\ br_have (q_br q') + br_bits (q_br q') / 8 <= 4294967290)
  \/ (exists k q', inf_iter k c q = Some q'
        /\ h_mode (s_hdr (q_st q')) = M_BAD)
  \/ (exists n s, inf_loop n c q = Some s
        /\ match s with
           | InfLeave q2 => q_ret q2 = q_ret q
           | InfCont _ => False
           | InfRet _ _ => False
           | InfDead _ => False
           | InfFuel => True
           end).

Hypothesis rtgz_tail_len : forall c q,
  zr_cflush_ok c ->
  h_wrap (s_hdr (q_st q)) = 6 ->
  h_flags (s_hdr (q_st q)) = 8 ->
  br_wf (q_br q) ->
  h_mode (s_hdr (q_st q)) = M_TYPE ->
  h_last (s_hdr (q_st q)) <> 0 ->
  (exists n q'', inf_loop n c q = Some (InfLeave q'')
     /\ q_ret q'' = q_ret q)
  \/ (exists n q'', inf_loop n c q = Some (InfLeave q'')
     /\ q_ret q'' = Z_DATA_ERROR)
  \/ (exists n q'', inf_loop n c q = Some (InfLeave q'')
     /\ q_ret q'' = Z_STREAM_END
     /\ ob_slice (q_ob q'') 0 (o_put (q_ob q''))
        = ob_slice (q_ob q) 0 (o_put (q_ob q))
     /\ h_mode (s_hdr (q_st q'')) = M_DONE
     /\ w_wsize (s_win (q_st q'')) = w_wsize (s_win (q_st q))
     /\ (64 <= length (br_stream (q_br q)))%nat).

Hypothesis rtgz_dec_split : forall bits1 bits2 out rem,
  dec_stream_from (bits1 ++ bits2) [] = Some (out, rem) ->
  (length bits2 <= length rem)%nat ->
  (exists k, length bits2 = (8 * k)%nat) ->
  dec_stream bits1 = Some out.

Theorem rtgz_core_asm : forall cap body tc tn y,
  0 <= cap ->
  cap <= 4294967295 ->
  zlen (zr_gzip_header lv ++ body ++ zr_le32 tc ++ zr_le32 tn)
    <= 4294967290 ->
  Forall (fun b => 0 <= b < 256)
    (zr_gzip_header lv ++ body ++ zr_le32 tc ++ zr_le32 tn) ->
  zr_inflate Z_FINISH 31 cap
    (zr_gzip_header lv ++ body ++ zr_le32 tc ++ zr_le32 tn) = Some y ->
  dec_stream (bytes_bits body) = Some y.
Proof using lv rtgz_body_walk_flags rtgz_tail_len rtgz_dec_split.
  intros cap body tc tn y Hc0 Hcap Henc HBy.
  set (rest := body ++ zr_le32 tc ++ zr_le32 tn) in *.
  unfold zr_inflate.
  rewrite zr_init_31.
  unfold zr_inf_call, inflate_model.
  cbv beta iota zeta.
  cbn [g_state_null g_out_null g_in_null g_st g_z g_inbuf g_next_in
       g_avail_in g_outbuf g_next_out g_avail_out g_flush g_walloc
       g_wfresh orb andb negb].
  rewrite zr_gz_q0.
  match goal with |- context [inf_loop _ ?C _] => set (C0 := C) end.
  assert (HC0 : zr_cflush_ok C0).
  { unfold zr_cflush_ok, C0, inf_ctx. cbn [n_flush g_flush].
    unfold Z_FINISH, Z_BLOCK, Z_TREES. split; lia. }
  match goal with |- context [inf_loop ?F ?C ?Q] =>
    destruct (inf_loop F C Q) as [s|] eqn:ELOOP
  end;
  cbv beta iota;
  [ intro Hrun | discriminate ].
  (* the header entry, at the loop's ctx *)
  destruct (rtgz_entry lv zr_gz0 rest zzero 0 cap) as [z2 HE].
  change zr_ic with C0 in HE.
  set (qe := zrq (zr_gist M_TYPE 0 8 (crc32_z 0 true 0 []) 0) z2
                 (zr_gzip_header lv ++ rest) 10 zzero 0 cap) in HE.
  (* the walk-entry bundle at qe *)
  assert (HBW : br_wf (q_br qe)).
  { apply zr_zrq_brwf; [| exact HBy].
    rewrite zlen_app, rtgz_hdr_len. unfold zlen. lia. }
  assert (He : zr_body_entry qe).
  { unfold zr_body_entry.
    refine (conj HBW (conj _ (conj _ (conj _ (conj _ (conj _
              (conj _ (conj _ (conj _ (conj _ _)))))))))).
    - unfold qe, zrq. cbn [q_ob o_put]. lia.
    - unfold qe, zrq. cbn [q_ob o_left]. lia.
    - unfold qe, zrq. cbn [q_ob q_out o_put o_left]. lia.
    - unfold qe, zrq. cbn [q_out]. lia.
    - reflexivity.
    - unfold qe, zrq, zr_gist. cbn [q_st s_tab t_sane]. lia.
    - reflexivity.
    - reflexivity.
    - apply zr_haligned_bits0. reflexivity.
    - unfold qe, zrq. cbn [q_br br_have br_bits].
      change (0 / 8) with 0. lia. }
  (* the walk at qe *)
  destruct (rtgz_body_walk_flags C0 qe HC0 He ltac:(reflexivity))
    as [ (k & q' & out & HI & HD & HS & Hwf' & Hop' & Hol' & Hsum & Hm'
          & Hl' & Hr' & Hin' & Hout' & Hwr' & Hfl' & Hck' & Hto' & Hws'
          & Hwh' & Hsn' & Hha' & Hbud')
       | [ (k & q' & HI & HB)
         | (n1 & s' & HL & HM) ] ].
  - (* AGREEMENT: the gzip tail at q' *)
    destruct (rtgz_tail_len C0 q' HC0
                ltac:(rewrite Hwr'; reflexivity)
                ltac:(rewrite Hfl'; reflexivity)
                Hwf' Hm' Hl')
      as [ (n2 & qx & HT & Hr2)
         | [ (n2 & qx & HT & Hr2)
           | (n2 & qx & HT & Hr2 & Hob2 & Hmd2 & Hwsz2 & Hslen) ] ].
    + (* ret preserved = Z_OK: not STREAM_END *)
      pose proof (zr_iterloop_compose k C0 qe q' n2 _ HI HT) as HC1.
      pose proof (inf_loop_after_iter 2 C0 _ qe _ _ HE HC1) as HC.
      pose proof (zr_loop_uniq _ _ _ _ _ _ ELOOP HC) as ->.
      cbv beta iota in Hrun.
      destruct (inf_leave C0 qx) as [q3 r] eqn:ELV.
      try rewrite ELV in Hrun; cbv beta iota in Hrun.
      assert (Hne : r <> Z_STREAM_END).
      { pose proof (zr_leave_ret_ne C0 qx) as HNE.
        rewrite ELV in HNE. cbn [snd] in HNE.
        apply HNE. rewrite Hr2, Hr'. vm_compute. lia. }
      cbn [r_ret r_q] in Hrun.
      rewrite (proj2 (Z.eqb_neq _ _) Hne) in Hrun.
      discriminate Hrun.
    + (* DATA_ERROR: not STREAM_END *)
      pose proof (zr_iterloop_compose k C0 qe q' n2 _ HI HT) as HC1.
      pose proof (inf_loop_after_iter 2 C0 _ qe _ _ HE HC1) as HC.
      pose proof (zr_loop_uniq _ _ _ _ _ _ ELOOP HC) as ->.
      cbv beta iota in Hrun.
      destruct (inf_leave C0 qx) as [q3 r] eqn:ELV.
      try rewrite ELV in Hrun; cbv beta iota in Hrun.
      assert (Hne : r <> Z_STREAM_END).
      { pose proof (zr_leave_ret_ne C0 qx) as HNE.
        rewrite ELV in HNE. cbn [snd] in HNE.
        apply HNE. rewrite Hr2.
        unfold Z_DATA_ERROR, Z_STREAM_END. lia. }
      cbn [r_ret r_q] in Hrun.
      rewrite (proj2 (Z.eqb_neq _ _) Hne) in Hrun.
      discriminate Hrun.
    + (* Z_STREAM_END: the success path *)
      pose proof (zr_iterloop_compose k C0 qe q' n2 _ HI HT) as HC1.
      pose proof (inf_loop_after_iter 2 C0 _ qe _ _ HE HC1) as HC.
      pose proof (zr_loop_uniq _ _ _ _ _ _ ELOOP HC) as ->.
      cbv beta iota in Hrun.
      destruct (inf_leave C0 qx) as [q3 r] eqn:ELV.
      try rewrite ELV in Hrun; cbv beta iota in Hrun.
      destruct (zr_leave_done_fin C0 qx ltac:(reflexivity) Hr2 Hmd2
                  ltac:(rewrite Hwsz2, Hws'; reflexivity))
        as (Hr3 & Hob3).
      rewrite ELV in Hr3, Hob3. cbn [fst snd] in Hr3, Hob3.
      rewrite Hr3 in Hrun.
      rewrite Z.eqb_refl in Hrun.
      cbn [r_ret r_q] in Hrun.
      injection Hrun as <-.
      rewrite Hob3, Hob2, HS.
      (* the dec split: HD is over bytes_bits (body ++ trailer) *)
      replace (ob_slice (q_ob qe) 0 (o_put (q_ob qe)))
        with (@nil Z) in HD by reflexivity.
      assert (HBS : br_stream (q_br qe) = bytes_bits rest).
      { unfold qe, zrq. cbn [q_br].
        replace (zlen (zr_gzip_header lv ++ rest) - 10) with (zlen rest)
          by (rewrite zlen_app, rtgz_hdr_len; lia).
        replace 10 with (zlen (zr_gzip_header lv))
          by (apply rtgz_hdr_len).
        apply zr_br_stream_at. }
      rewrite HBS in HD.
      unfold rest in HD. rewrite bytes_bits_app in HD.
      apply (rtgz_dec_split _ _ _ _ HD).
      { rewrite bytes_bits_length, length_app.
        unfold zr_le32. cbn [length].
        lia. }
      exists (length (zr_le32 tc ++ zr_le32 tn)).
      apply bytes_bits_length.
  - (* BAD: one more step to the DATA_ERROR leave *)
    pose proof (zr_bad_absorb C0 q' HB) as HBA.
    pose proof (zr_iterloop_compose k C0 qe q' 1 _ HI HBA) as HC1.
    pose proof (inf_loop_after_iter 2 C0 _ qe _ _ HE HC1) as HC.
    pose proof (zr_loop_uniq _ _ _ _ _ _ ELOOP HC) as ->.
    cbv beta iota in Hrun.
    destruct (inf_leave C0 (qset_ret q' Z_DATA_ERROR)) as [q3 r] eqn:ELV.
    try rewrite ELV in Hrun; cbv beta iota in Hrun.
    assert (Hne : r <> Z_STREAM_END).
    { pose proof (zr_leave_ret_ne C0 (qset_ret q' Z_DATA_ERROR)) as HNE.
      rewrite ELV in HNE. cbn [snd] in HNE.
      apply HNE.
      cbn [q_ret qset_ret].
      unfold Z_DATA_ERROR, Z_STREAM_END. lia. }
    cbn [r_ret r_q] in Hrun.
    rewrite (proj2 (Z.eqb_neq _ _) Hne) in Hrun.
    discriminate Hrun.
  - (* EXIT: leave with the entry ret, or fuel *)
    pose proof (inf_loop_after_iter 2 C0 _ qe _ _ HE HL) as HC.
    pose proof (zr_loop_uniq _ _ _ _ _ _ ELOOP HC) as ->.
    destruct s' as [q2|q2|q2 r0|m0|].
    + contradiction HM.
    + (* InfLeave, ret preserved = Z_OK *)
      cbv beta iota in Hrun.
      destruct (inf_leave C0 q2) as [q3 r] eqn:ELV.
      try rewrite ELV in Hrun; cbv beta iota in Hrun.
      assert (Hne : r <> Z_STREAM_END).
      { pose proof (zr_leave_ret_ne C0 q2) as HNE.
        rewrite ELV in HNE. cbn [snd] in HNE.
        apply HNE.
        rewrite HM.
        vm_compute. lia. }
      cbn [r_ret r_q] in Hrun.
      rewrite (proj2 (Z.eqb_neq _ _) Hne) in Hrun.
      discriminate Hrun.
    + contradiction HM.
    + contradiction HM.
    + (* InfFuel *)
      cbv beta iota in Hrun.
      discriminate Hrun.
Qed.

End RtGzipAsm.

(** The composition (ZrGzipAsm.zr_gzip_core_final's discharge, at every level), with the two leg Props closed as
    Q6FaceFinal does. *)
Theorem rtgz_core_final : forall lv cap body tc tn y,
    0 <= cap ->
    cap <= 4294967295 ->
    zlen (zr_gzip_header lv ++ body ++ zr_le32 tc ++ zr_le32 tn)
      <= 4294967290 ->
    Forall (fun b => 0 <= b < 256)
      (zr_gzip_header lv ++ body ++ zr_le32 tc ++ zr_le32 tn) ->
    zr_inflate Z_FINISH 31 cap
      (zr_gzip_header lv ++ body ++ zr_le32 tc ++ zr_le32 tn) = Some y ->
    dec_stream (bytes_bits body) = Some y.
Proof.
  intros lv.
  apply (rtgz_core_asm lv).
  - intros c q Hc He Hm.
    exact (zr_body_walk_fuel (S (length (br_stream (q_br q)))) c q
             zr_huff_fixed_holds zr_huff_dyn_leg_holds Hc ltac:(lia) He Hm).
  - exact zr_gz_tail.
  - exact dec_stream_split.
Qed.

(* ==========================================================================
   2.  The face at every level (Q6GzipFace's reduction, generalised).
   ========================================================================== *)

Theorem rtgz_face_final : forall lv, ZR_InflaterConsumes 31 (ZR_FramedGzip lv).
Proof.
  intros lv.
  unfold ZR_InflaterConsumes.
  intros x enc flush cap HX HF HFl Hxcap Hcap Henc HBy [y Hy].
  destruct HF as [body [Heq HB]].
  subst enc.
  assert (HyF : zr_inflate Z_FINISH 31 cap
                  (zr_gzip_header lv ++ body
                   ++ zr_le32 (crc32_z zr_crc_init false 0 x)
                   ++ zr_le32 (zlen x)) = Some y).
  { apply (zr_inflate_to_finish flush); [| | exact Hy];
      destruct HFl as [-> | ->];
      unfold Z_NO_FLUSH, Z_FINISH, Z_BLOCK, Z_TREES; lia. }
  assert (Hcap0 : 0 <= cap) by (unfold zlen in Hxcap; lia).
  pose proof (rtgz_core_final lv cap body (crc32_z zr_crc_init false 0 x) (zlen x) y
                Hcap0 Hcap Henc HBy HyF) as HD.
  unfold BodyDecodesTo in HB.
  rewrite HB in HD. injection HD as <-.
  exact Hy.
Qed.

(** The level-9 instance is the campaign's own face, by conversion. *)
Example rtgz_face_l9 : ZRepro_Inflater_gzip.
Proof. exact (rtgz_face_final 9). Qed.

(* ==========================================================================
   3.  [zr_inflate_fun]: decoding a gzip-framed stream is a function of the
       stream, at every capacity that succeeds.
   ========================================================================== *)

(** Any capacity: a successful one-call inflate of an [lv]-framed stream of [x] answers [x], whatever its capacity
    (no [zlen x <= cap] premise, unlike the face), under either whole-stream flush. *)
Theorem zr_inflate_any_cap : forall lv x enc flush cap y,
  ZR_FramedGzip lv enc x ->
  ZR_Flush1 flush ->
  0 <= cap <= 4294967295 ->
  zlen enc <= 4294967290 ->
  Forall (fun b => 0 <= b < 256) enc ->
  zr_inflate flush 31 cap enc = Some y ->
  y = x.
Proof.
  intros lv x enc flush cap y HF HFl Hcap Henc HBy Hy.
  destruct HF as [body [Heq HB]].
  subst enc.
  assert (HyF : zr_inflate Z_FINISH 31 cap
                  (zr_gzip_header lv ++ body
                   ++ zr_le32 (crc32_z zr_crc_init false 0 x)
                   ++ zr_le32 (zlen x)) = Some y).
  { apply (zr_inflate_to_finish flush); [| | exact Hy];
      destruct HFl as [-> | ->];
      unfold Z_NO_FLUSH, Z_FINISH, Z_BLOCK, Z_TREES; lia. }
  pose proof (rtgz_core_final lv cap body (crc32_z zr_crc_init false 0 x) (zlen x) y
                (proj1 Hcap) (proj2 Hcap) Henc HBy HyF) as HD.
  unfold BodyDecodesTo in HB.
  rewrite HB in HD. injection HD as <-.
  reflexivity.
Qed.

(** [zr_inflate_fun]: two successful decodes of one gzip-framed stream, at any two capacities and either
    whole-stream flush, give the same bytes. *)
Theorem zr_inflate_fun : forall lv x enc f1 f2 n1 n2 y1 y2,
  ZR_FramedGzip lv enc x ->
  zlen enc <= 4294967290 ->
  Forall (fun b => 0 <= b < 256) enc ->
  ZR_Flush1 f1 -> ZR_Flush1 f2 ->
  0 <= n1 <= 4294967295 -> 0 <= n2 <= 4294967295 ->
  zr_inflate f1 31 n1 enc = Some y1 ->
  zr_inflate f2 31 n2 enc = Some y2 ->
  y1 = y2.
Proof.
  intros lv x enc f1 f2 n1 n2 y1 y2 HF Henc HBy H1 H2 Hn1 Hn2 E1 E2.
  rewrite (zr_inflate_any_cap lv x enc f1 n1 y1 HF H1 Hn1 Henc HBy E1).
  rewrite (zr_inflate_any_cap lv x enc f2 n2 y2 HF H2 Hn2 Henc HBy E2).
  reflexivity.
Qed.
