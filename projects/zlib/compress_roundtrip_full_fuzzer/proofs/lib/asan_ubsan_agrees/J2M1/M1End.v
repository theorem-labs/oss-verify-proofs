(*         (J2-M1,           ): M1_end at M1Session r1. An ended session's output decodes, in one Z_NO_FLUSH call
   at capacity |fed|, to the bytes fed, at zlib (wbits 15) and gzip (wbits 31) framing.

   Two halves, both from landed one-call material:
   - SUCCESS (the pump answers): [m1_zl_pump] is RtL6ZPump.ZRepro_Pump_l6z_holds's proof (the level-6 zlib pump,
     generated from Gap7WrappersD's) and [m1_gz_pump] is g-residue's RtGzPump.rtgz_pump_at's proof (c74a8b4b's
     sibling 499ec713), each with its emitter supply turned into premises: the frame, the strict body row, the
     bytes and the avail_in fit. Nothing else in those proofs reads the emitter.
   - THE ANSWER IS fed: Q6FaceFinal.zr_zlib_face_final (wbits 15) and g-residue's RtGzFace.rtgz_face_final (wbits
     31, every level's header, e349db7c), with Composite.zr_huff_dyn_leg_holds.
   The gzip header's XFL is one of three levels' ([M1Session.m1_xfl_lv]). *)
From Stdlib Require Import ZArith List Lia Bool.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

(* Gap7WrappersD's context-shed Zify pre-hook, file-local (as RtGzPump). *)
Ltac m1end_shed :=
  repeat match goal with
  | H : (_ <= _)%Z |- _ => revert H
  | H : (_ < _)%Z |- _ => revert H
  | H : (_ >= _)%Z |- _ => revert H
  | H : (_ > _)%Z |- _ => revert H
  | H : @eq Z _ _ |- _ => revert H
  | H : not _ |- _ => revert H
  | H : @eq bool _ _ |- _ => revert H
  | H : @eq nat _ _ |- _ => revert H
  | H : (_ <= _)%nat |- _ => revert H
  | H : (_ < _)%nat |- _ => revert H
  | H : (_ >= _)%nat |- _ => revert H
  | H : (_ > _)%nat |- _ => revert H
  | H : @eq N _ _ |- _ => revert H
  | H : (_ <= _)%N |- _ => revert H
  | H : (_ < _)%N |- _ => revert H
  | H : _ /\ _ |- _ => revert H
  | H : _ \/ _ |- _ => revert H
  | H : _ <-> _ |- _ => revert H
  end;
  repeat match goal with H : _ |- _ => clear H end.
Local Ltac Zify.zify_pre_hook ::= m1end_shed.

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.PngModel Require Import
  Base Checksum Chunk Bits ZBitsIn Inflate DeflateSpec StepReach
  DynTblOkHolds.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.DeclIface OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZRepro OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZReproL0E OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZReproL0C OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZReproQ6A OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZReproQ6I OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZReproQ6W OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W2Stream OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Q6AsmSupport OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Q6RawTail OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Q6ZlibEntry OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Q6GzipEntry OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.GtInfTotal OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.GtAdlerChunk OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.GtCrcChunk OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.GtDecPump OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZRRawShell OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZrRawAsm OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZREmitClose OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Gap7Strict OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Gap7WrappersD OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.RtGzEntry.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Decapp OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.DecappStrict OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Q6TailPos OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZREmitDecode OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZReproG6RawLen OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.GtBodySelect OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.BsAsm OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Q6FaceFinal OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Composite OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.RtGzFace.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.J2M1 Require Import M1Session.
Import SymbolIdDeclIface.
Local Open Scope Z_scope.

(** The zlib pump on any strictly framed stream (RtL6ZPump's proof, emitter supply as premises). *)
Lemma m1_zl_pump : forall x enc b0 b1 body ad cap remb,
  ZR_Input x ->
  ZlibFramed enc b0 b1 body ad -> ZlibHeaderOk b0 b1 -> TrailerMatchesPayload ad x ->
  dec_stream_from_strict (bytes_bits body) [] = Some (x, remb) -> (length remb < 8)%nat ->
  Forall (fun b => 0 <= b < 256) enc -> zlen enc <= 4294967290 ->
  zlen x <= cap -> cap <= 4294967295 ->
  exists y, zr_inflate Z_FINISH 15 cap enc = Some y.
Proof.
  intros x enc b0 b1 body ad cap remb Hx Hfr Hhok Htm EDS Hpadb HBy Hlen Hcap Hcap32.
  assert (Hxn : 0 <= zlen x) by (unfold zlen; lia).
  unfold ZlibFramed in Hfr.
  set (REST := body ++ be32 ad) in *.
  assert (Hln : 0 <= zlen enc) by (unfold zlen; lia).
  (* byte facts through the frame split *)
  pose proof HBy as HBy2.
  rewrite Hfr in HBy2.
  apply Forall_app in HBy2. destruct HBy2 as [Hhd _].
  assert (Hb0 : 0 <= b0 < 256) by (exact (Forall_inv Hhd)).
  assert (Hb1 : 0 <= b1 < 256)
    by (exact (Forall_inv (Forall_inv_tail Hhd))).
  (* the trailer value's range *)
  assert (HAD : 0 <= ad < 4294967296).
  { rewrite Htm. unfold adler_init.
    assert (HV : AdVal (adler32_z (adler32_z 0 true []) false x)).
    { apply adval_step; [exact adval_init|].
      split; [| intro K; discriminate K].
      intros b Hb. destruct Hx as [HxF _].
      rewrite Forall_forall in HxF. exact (HxF b Hb). }
    exact (proj2 HV). }
  (* open the driver *)
  unfold zr_inflate.
  rewrite zr_init_15'.
  unfold zr_inf_call.
  match goal with |- context [inflate_model ?a] => set (A := a) end.
  assert (HR : ReachSt (inf_st0 A)).
  { apply (reach_entry_fresh zr_zz0 zr_zi0 15 A zr_init_15').
    - reflexivity.
    - exact (zlist_bytes enc HBy).
    - unfold A. cbn [g_avail_in]. lia.
    - unfold A. cbn [g_avail_out]. lia.
    - intros j. unfold A. cbn [g_outbuf]. cbv [zzero zconst]. lia. }
  destruct (inflate_model_total_reach DynTblOk_holds A
              eq_refl eq_refl eq_refl HR) as (r & Hrun & _).
  (* the driver's entry state, in the walk's zrq spelling *)
  assert (E0 : inf_st0 A = zrq zr_zi0 zr_zz0 ([b0; b1] ++ REST) 0 zzero 0 cap).
  { rewrite <- Hfr.
    unfold A, inf_st0, zrq.
    cbn [g_st g_z g_inbuf g_avail_in g_next_in g_outbuf g_next_out
         g_avail_out g_flush].
    replace (h_mode (s_hdr zr_zi0)) with M_HEAD by reflexivity.
    cbn [s_hold s_bits].
    f_equal; f_equal; first [reflexivity | lia
                            | f_equal; first [reflexivity | lia]]. }
  assert (EC : inf_ctx A = zr_ic) by reflexivity.
  assert (HCfl : zr_cflush_ok zr_ic).
  { unfold zr_cflush_ok, zr_ic. cbn [n_flush].
    unfold Z_FINISH, Z_BLOCK, Z_TREES. split; lia. }
  (* the header step (FDICT-clear projected from Hhok's 4th clause, F2) *)
  destruct (zr_zl_entry_pos zr_zz0 b0 b1 REST zzero 0 cap Hb0 Hb1 Hhok
              (proj2 (proj2 (proj2 Hhok))))
    as (z1 & dm & Hstep).
  set (q1 := zrq (zr_zist_t M_TYPE dm) z1 ([b0; b1] ++ REST) 2 zzero 0 cap).
  pose proof (inf_iter_one zr_ic _ q1 Hstep) as HI1.
  (* length bookkeeping *)
  assert (HLE : zlen ([b0; b1] ++ REST) = zlen enc) by (rewrite Hfr; reflexivity).
  assert (HL2 : zlen ([b0; b1] ++ REST) = 2 + zlen REST).
  { rewrite zlen_app. replace (zlen [b0; b1]) with 2 by reflexivity. lia. }
  assert (HRn : 0 <= zlen REST) by (unfold zlen; lia).
  (* the entry band at the post-header state *)
  assert (Hwf1 : br_wf (q_br q1)).
  { unfold q1, zrq, br_wf. cbn [q_br br_bits br_hold br_have br_in].
    refine (conj _ (conj _ (conj _ _))).
    - lia.
    - change (Z.shiftl 1 0) with 1. lia.
    - lia.
    - intros i. apply zlist_bytes. rewrite <- Hfr. exact HBy. }
  assert (Hentry1 : zr_body_entry q1).
  { unfold zr_body_entry.
    refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _
             (conj _ (conj _ (conj _ _)))))))))).
    - exact Hwf1.
    - unfold q1, zrq. cbn. lia.
    - unfold q1, zrq. cbn. lia.
    - unfold q1, zrq. cbn. lia.
    - exact Hcap32.
    - reflexivity.
    - unfold q1, zrq. cbn. lia.
    - reflexivity.
    - reflexivity.
    - apply zr_haligned_bits0. reflexivity.
    - unfold q1, zrq. cbn [q_br br_have br_bits].
      change (0 / 8) with 0. lia. }
  (* the stream view at the post-header state *)
  assert (EBR : q_br q1 = {| br_in := zlist ([b0; b1] ++ REST);
                             br_have := zlen REST;
                             br_next := zlen [b0; b1];
                             br_hold := 0; br_bits := 0 |}).
  { unfold q1, zrq. cbn [q_br].
    f_equal; first [reflexivity | lia]. }
  assert (EST : br_stream (q_br q1) = bytes_bits REST)
    by (rewrite EBR; exact (zr_br_stream_at [b0; b1] REST 0)).
  assert (Hdec1 : dec_stream_from_strict (br_stream (q_br q1))
                    (ob_slice (q_ob q1) 0 (o_put (q_ob q1)))
                  = Some (x, remb ++ bytes_bits (be32 ad))).
  { rewrite EST. unfold REST.
    rewrite w2_bytes_bits_app.
    replace (ob_slice (q_ob q1) 0 (o_put (q_ob q1))) with (@nil Z)
      by reflexivity.
    exact (DecappStrict.dec_stream_from_strict_app _ _ _ _ _
             (Decapp.bytes_bits_mod8 _) EDS). }
  (* THE SELECTION *)
  pose proof BsAsm.zr_body_select_holds as HselC.
  destruct (HselC zr_ic q1 x (remb ++ bytes_bits (be32 ad))
              HCfl Hentry1 ltac:(reflexivity) Hdec1 ltac:(exact Hcap))
    as (k & q' & HI & Hrem & HS & Hwf' & Hop' & Hol' & Hsum & Hm' & Hl'
        & Hr' & Hin' & Hout' & Hwr' & Hfl' & Hws' & Hwh' & Hsn' & Hha'
        & Hbud' & Hck' & Htot').
  (* the check tail (Q6TailPos.zr_zl_tail_pos; see RtL6ZPump for the tie and the nil-fixed-point premise) *)
  destruct (Q6TailPos.zr_zl_tail_pos q' remb ad
              ltac:(rewrite Hwr'; reflexivity)
              ltac:(rewrite Hfl'; reflexivity)
              Hm' Hl' Hwf' Hha'
              ltac:(rewrite Hout', Hsum; unfold q1, zrq; cbn; lia)
              Hrem
              Hpadb
              HAD
              ltac:(rewrite Hfl', Hck', HS;
                    replace (h_flags (s_hdr (q_st q1))) with 0
                      by reflexivity;
                    replace (h_check (s_hdr (q_st q1)))
                      with (adler32_z 0 true []) by reflexivity;
                    unfold upd_check;
                    change (0 =? 0) with true; cbv iota;
                    rewrite Htm; unfold adler_init; reflexivity)
              ltac:(rewrite Hfl', Hck';
                    replace (h_flags (s_hdr (q_st q1))) with 0
                      by reflexivity;
                    replace (h_check (s_hdr (q_st q1)))
                      with (adler32_z 0 true []) by reflexivity;
                    unfold upd_check;
                    change (0 =? 0) with true; cbv iota;
                    exact (Q6TailPos.adler32_z_nil_fix _ adval_init)))
    as (n & q2 & HL & Hret2 & Hmd2 & Hwsz2).
  (* compose the run *)
  assert (HIall : inf_iter (1 + k) zr_ic
                    (zrq zr_zi0 zr_zz0 ([b0; b1] ++ REST) 0 zzero 0 cap)
                  = Some q').
  { rewrite (inf_iter_add 1 k zr_ic _ q1 HI1). exact HI. }
  pose proof (zr_iterloop_compose (1 + k) zr_ic _ q' n _ HIall HL) as HC.
  (* resolve the driver's loop *)
  pose proof Hrun as HrunG.
  unfold inflate_model in Hrun.
  cbv beta zeta in Hrun.
  replace (g_state_null A || g_out_null A
           || g_in_null A && negb (g_avail_in A =? 0))%bool
    with false in Hrun by reflexivity.
  cbv beta iota in Hrun.
  rewrite E0, EC in Hrun.
  destruct (inf_loop
              (inf_fuel (zrq zr_zi0 zr_zz0 ([b0; b1] ++ REST) 0 zzero 0 cap))
              zr_ic (zrq zr_zi0 zr_zz0 ([b0; b1] ++ REST) 0 zzero 0 cap))
    as [s|] eqn:ELOOP;
    [| discriminate Hrun].
  assert (Es : s = InfLeave q2)
    by (exact (zr_loop_uniq _ _ _ _ _ _ ELOOP HC)).
  subst s.
  cbv beta iota in Hrun.
  destruct (inf_leave zr_ic q2) as [q3 r0] eqn:ELV.
  cbv beta iota in Hrun.
  injection Hrun as Hr. subst r.
  destruct (zr_leave_done_fin zr_ic q2 ltac:(reflexivity) Hret2 Hmd2
              ltac:(rewrite Hwsz2, Hws'; reflexivity))
    as (Hr3 & _).
  rewrite ELV in Hr3. cbn [snd] in Hr3. subst r0.
  rewrite HrunG.
  cbn [r_ret r_q].
  rewrite Z.eqb_refl.
  eexists. reflexivity.
Qed.

(** The gzip pump on any strictly framed stream with a level's header (RtGzPump.rtgz_pump_at's proof, emitter
    supply as premises). *)
Lemma m1_gz_pump : forall lv x body cap remb enc,
  ZR_Input x ->
  dec_stream_from_strict (bytes_bits body) [] = Some (x, remb) -> (length remb < 8)%nat ->
  enc = zr_gzip_header lv ++ body
        ++ zr_le32 (crc32_z zr_crc_init false 0 x) ++ zr_le32 (zlen x) ->
  Forall (fun b => 0 <= b < 256) enc -> zlen enc <= 4294967290 ->
  zlen x <= cap -> cap <= 4294967295 ->
  exists y, zr_inflate Z_FINISH 31 cap enc = Some y.
Proof.
  intros lv x body cap remb enc Hx EDS Hpadb Heq HBy Hlen Hcap Hcap32.
  assert (Hxn : 0 <= zlen x) by (unfold zlen; lia).
  set (CRCV := crc32_z zr_crc_init false 0 x) in *.
  set (TRL := zr_le32 CRCV ++ zr_le32 (zlen x)) in *.
  set (REST := body ++ TRL) in *.
  assert (Hln : 0 <= zlen enc) by (unfold zlen; lia).
  (* trailer value facts *)
  assert (HCRCv : 0 <= CRCV < 4294967296).
  { unfold CRCV, zr_crc_init.
    change (crc32_z (crc32_z 0 true 0 []) false 0 x)
      with (crc32_z_at (crc32_z 0 true 0 []) 0 x).
    apply crc32_z_at_val.
    intros b Hb. destruct Hx as [HxF _].
    rewrite Forall_forall in HxF. exact (HxF b Hb). }
  assert (HISZ : 0 <= zlen x < 4294967296).
  { destruct Hx as [_ HxM]. unfold ZR_MAX_INPUT in HxM. lia. }
  (* open the driver *)
  unfold zr_inflate.
  rewrite zr_init_31.
  unfold zr_inf_call.
  match goal with |- context [inflate_model ?a] => set (A := a) end.
  assert (HR : ReachSt (inf_st0 A)).
  { apply (reach_entry_fresh zr_gz0 (zr_gist M_HEAD 0 (-1) 0 0) 31 A
             zr_init_31).
    - reflexivity.
    - exact (zlist_bytes enc HBy).
    - unfold A. cbn [g_avail_in]. lia.
    - unfold A. cbn [g_avail_out]. lia.
    - intros j. unfold A. cbn [g_outbuf]. cbv [zzero zconst]. lia. }
  destruct (inflate_model_total_reach DynTblOk_holds A
              eq_refl eq_refl eq_refl HR) as (r & Hrun & _).
  (* the driver's entry state, in the walk's zrq spelling *)
  assert (E0 : inf_st0 A
               = zrq (zr_gist M_HEAD 0 (-1) 0 0) zr_gz0
                     (zr_gzip_header lv ++ REST) 0 zzero 0 cap).
  { rewrite <- Heq.
    unfold A, inf_st0, zrq.
    cbn [g_st g_z g_inbuf g_avail_in g_next_in g_outbuf g_next_out
         g_avail_out g_flush].
    replace (h_mode (s_hdr (zr_gist M_HEAD 0 (-1) 0 0))) with M_HEAD
      by reflexivity.
    cbn [s_hold s_bits].
    f_equal; f_equal; first [reflexivity | lia
                            | f_equal; first [reflexivity | lia]]. }
  assert (EC : inf_ctx A = zr_ic) by reflexivity.
  assert (HCfl : zr_cflush_ok zr_ic).
  { unfold zr_cflush_ok, zr_ic. cbn [n_flush].
    unfold Z_FINISH, Z_BLOCK, Z_TREES. split; lia. }
  (* the positive header walk, at level lv *)
  destruct (rtgz_entry lv zr_gz0 REST zzero 0 cap) as (z2 & HI2).
  set (q1 := zrq (zr_gist M_TYPE 0 8 (crc32_z 0 true 0 []) 0) z2
                 (zr_gzip_header lv ++ REST) 10 zzero 0 cap).
  (* length bookkeeping *)
  pose proof (rtgz_hdr_len lv) as HL10.
  assert (HLE : zlen (zr_gzip_header lv ++ REST) = zlen enc)
    by (rewrite Heq; reflexivity).
  assert (HL2 : zlen (zr_gzip_header lv ++ REST) = 10 + zlen REST).
  { rewrite zlen_app. lia. }
  assert (HRn : 0 <= zlen REST) by (unfold zlen; lia).
  (* the entry band at the post-header state *)
  assert (Hwf1 : br_wf (q_br q1)).
  { unfold q1, zrq, br_wf. cbn [q_br br_bits br_hold br_have br_in].
    refine (conj _ (conj _ (conj _ _))).
    - lia.
    - change (Z.shiftl 1 0) with 1. lia.
    - lia.
    - intros i. apply zlist_bytes. rewrite <- Heq. exact HBy. }
  assert (Hentry1 : zr_body_entry q1).
  { unfold zr_body_entry.
    refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _
             (conj _ (conj _ (conj _ _)))))))))).
    - exact Hwf1.
    - unfold q1, zrq. cbn. lia.
    - unfold q1, zrq. cbn. lia.
    - unfold q1, zrq. cbn. lia.
    - exact Hcap32.
    - reflexivity.
    - unfold q1, zrq. cbn. lia.
    - reflexivity.
    - reflexivity.
    - apply zr_haligned_bits0. reflexivity.
    - unfold q1, zrq. cbn [q_br br_have br_bits].
      change (0 / 8) with 0. lia. }
  (* the stream view at the post-header state *)
  assert (EBR : q_br q1 = {| br_in := zlist (zr_gzip_header lv ++ REST);
                             br_have := zlen REST;
                             br_next := zlen (zr_gzip_header lv);
                             br_hold := 0; br_bits := 0 |}).
  { unfold q1, zrq. cbn [q_br].
    f_equal; first [reflexivity | lia]. }
  assert (EST : br_stream (q_br q1) = bytes_bits REST)
    by (rewrite EBR; exact (zr_br_stream_at (zr_gzip_header lv) REST 0)).
  assert (Hdec1 : dec_stream_from_strict (br_stream (q_br q1))
                    (ob_slice (q_ob q1) 0 (o_put (q_ob q1)))
                  = Some (x, remb ++ bytes_bits TRL)).
  { rewrite EST. unfold REST.
    rewrite w2_bytes_bits_app.
    replace (ob_slice (q_ob q1) 0 (o_put (q_ob q1))) with (@nil Z)
      by reflexivity.
    exact (DecappStrict.dec_stream_from_strict_app _ _ _ _ _
             (Decapp.bytes_bits_mod8 _) EDS). }
  (* THE SELECTION *)
  pose proof BsAsm.zr_body_select_holds as HselC.
  destruct (HselC zr_ic q1 x (remb ++ bytes_bits TRL)
              HCfl Hentry1 ltac:(reflexivity) Hdec1 ltac:(exact Hcap))
    as (k & q' & HI & Hrem & HS & Hwf' & Hop' & Hol' & Hsum & Hm' & Hl'
        & Hr' & Hin' & Hout' & Hwr' & Hfl' & Hws' & Hwh' & Hsn' & Hha'
        & Hbud' & Hck' & Htot').
  (* output length *)
  assert (Hput : o_put (q_ob q') = zlen x).
  { rewrite <- HS. rewrite zlen_ob_slice; [reflexivity | exact Hop']. }
  (* the crc + isize tail (Q6TailPos.zr_gz_tail_pos) *)
  destruct (Q6TailPos.zr_gz_tail_pos q' remb CRCV (zlen x)
              ltac:(rewrite Hwr'; reflexivity)
              ltac:(rewrite Hfl'; reflexivity)
              Hm' Hl' Hwf' Hha'
              ltac:(rewrite Hout', Hsum; unfold q1, zrq; cbn; lia)
              Hrem
              Hpadb
              HCRCv HISZ
              ltac:(rewrite Hck', HS;
                    replace (h_check (s_hdr (q_st q1)))
                      with (crc32_z 0 true 0 []) by reflexivity;
                    unfold CRCV, zr_crc_init; reflexivity)
              ltac:(rewrite Hck';
                    replace (h_check (s_hdr (q_st q1)))
                      with (crc32_z 0 true 0 []) by reflexivity;
                    apply Q6TailPos.crc32_z_nil_fix;
                    change (crc32_z 0 true 0 []) with 0; lia)
              ltac:(rewrite Htot', Hput;
                    replace (h_total (s_hdr (q_st q1))) with 0
                      by reflexivity;
                    replace (0 + zlen x) with (zlen x) by lia;
                    change 4294967295 with (Z.ones 32);
                    rewrite Z.land_ones by lia;
                    apply Z.mod_small;
                    split; [lia | change (2 ^ 32) with 4294967296; lia]))
    as (n & q2 & HL & Hret2 & Hmd2 & Hwsz2).
  (* compose the run *)
  assert (HIall : inf_iter (2 + k) zr_ic
                    (zrq (zr_gist M_HEAD 0 (-1) 0 0) zr_gz0
                         (zr_gzip_header lv ++ REST) 0 zzero 0 cap)
                  = Some q').
  { rewrite (inf_iter_add 2 k zr_ic _ q1 HI2). exact HI. }
  pose proof (zr_iterloop_compose (2 + k) zr_ic _ q' n _ HIall HL) as HC.
  (* resolve the driver's loop *)
  pose proof Hrun as HrunG.
  unfold inflate_model in Hrun.
  cbv beta zeta in Hrun.
  replace (g_state_null A || g_out_null A
           || g_in_null A && negb (g_avail_in A =? 0))%bool
    with false in Hrun by reflexivity.
  cbv beta iota in Hrun.
  rewrite E0, EC in Hrun.
  destruct (inf_loop
              (inf_fuel (zrq (zr_gist M_HEAD 0 (-1) 0 0) zr_gz0
                             (zr_gzip_header lv ++ REST) 0 zzero 0 cap))
              zr_ic (zrq (zr_gist M_HEAD 0 (-1) 0 0) zr_gz0
                         (zr_gzip_header lv ++ REST) 0 zzero 0 cap))
    as [s|] eqn:ELOOP;
    [| discriminate Hrun].
  assert (Es : s = InfLeave q2)
    by (exact (zr_loop_uniq _ _ _ _ _ _ ELOOP HC)).
  subst s.
  cbv beta iota in Hrun.
  destruct (inf_leave zr_ic q2) as [q3 r0] eqn:ELV.
  cbv beta iota in Hrun.
  injection Hrun as Hr. subst r.
  destruct (zr_leave_done_fin zr_ic q2 ltac:(reflexivity) Hret2 Hmd2
              ltac:(rewrite Hwsz2, Hws'; reflexivity))
    as (Hr3 & _).
  rewrite ELV in Hr3. cbn [snd] in Hr3. subst r0.
  rewrite HrunG.
  cbn [r_ret r_q].
  rewrite Z.eqb_refl.
  eexists. reflexivity.
Qed.

(** From the Z_FINISH answer to the Z_NO_FLUSH one (ZReproL0E.zr_inflate_transfer). *)
Lemma m1_nf_of_fin : forall wb cap enc,
  (exists y, zr_inflate Z_FINISH wb cap enc = Some y) -> exists y, zr_inflate Z_NO_FLUSH wb cap enc = Some y.
Proof.
  intros wb cap enc [y Hy]. exists y.
  apply zr_inflate_transfer; [unfold Z_NO_FLUSH, Z_BLOCK; lia | unfold Z_NO_FLUSH, Z_TREES; lia | exact Hy].
Qed.

Theorem m1_end : M1_end.
Proof.
  intros wbits t fed Hw [Hfin Hbw] Hcap Hout.
  destruct Hfin as (Hfr & HbyF & HbyO & _).
  rewrite Hbw in Hfr. rewrite Hbw in HbyO.
  rewrite app_nil_r in Hfr. rewrite app_nil_r in HbyO.
  revert Hfr HbyO Hout.
  match goal with |- _ -> _ -> _ -> zr_inflate _ _ _ ?e = _ => generalize e end.
  intros enc Hfr HbyO Hout.
  assert (HX : ZR_Input fed) by (split; [exact HbyF | exact Hcap]).
  assert (Hc32 : zlen fed <= 4294967295) by (unfold ZR_MAX_INPUT in Hcap; lia).
  destruct Hw as [-> | ->];
    (destruct Hfr as [(Hz & b0 & b1 & body & ad & HZF & Hhok & Hst & Htm & _)
                     | [(Hg & xfl & body & Hxfl & Heq & Hst & _) | (Hr & _)]]; try lia).
  - pose proof Hst as (remb & EDS & Hpadb).
    destruct (m1_nf_of_fin 15 (zlen fed) enc
                (m1_zl_pump fed enc b0 b1 body ad (zlen fed) remb HX HZF Hhok Htm EDS Hpadb HbyO Hout
                   (Z.le_refl _) Hc32)) as [y Hy].
    exact (Q6FaceFinal.zr_zlib_face_final Composite.zr_huff_dyn_leg_holds fed enc Z_NO_FLUSH (zlen fed) HX
             (ex_intro _ b0 (ex_intro _ b1 (ex_intro _ body (ex_intro _ ad
                (conj HZF (conj Hhok (conj (m1_body_strict_decl body fed Hst) Htm)))))))
             (or_introl eq_refl) (Z.le_refl _) Hc32 Hout HbyO (ex_intro _ y Hy)).
  - pose proof Hst as (remb & EDS & Hpadb).
    destruct (m1_xfl_lv xfl Hxfl) as [lv Hlv]. rewrite Hlv in Heq.
    destruct (m1_nf_of_fin 31 (zlen fed) enc
                (m1_gz_pump lv fed body (zlen fed) remb enc HX EDS Hpadb Heq HbyO Hout (Z.le_refl _) Hc32))
      as [y Hy].
    exact (RtGzFace.rtgz_face_final lv fed enc Z_NO_FLUSH (zlen fed) HX
             (ex_intro _ body (conj Heq (m1_body_strict_decl body fed Hst)))
             (or_introl eq_refl) (Z.le_refl _) Hc32 Hout HbyO (ex_intro _ y Hy)).
Qed.
