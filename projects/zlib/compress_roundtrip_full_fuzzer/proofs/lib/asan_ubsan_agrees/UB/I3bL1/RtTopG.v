(* UB twin of                (pc-inflate           , I4d E1 measuring pass,                        ): Requires and qualified paths of link 1's model-dependent modules point at their UB twins. *)
(* P4 merged UB world (pc-inflate           ,                     ): live references to the other side's twins re-pointed. *)
(** * I3bL1.RtTopG — link 1 r3 for a gzip stream (              ,           ;        I3b link 1). NEW.

    [rt_top_gz]: at every windowBits the harness agreement allows for gzip (wrap 6, or 7 auto-detect), RT's one call
    over a J1 gzip stream at any room n with |X| <= n < 2^31 returns (Z_STREAM_END, |enc|, _, _, X), and every state
    its loop reaches satisfies RtDistW2 at 2 ^ j1_weff w. Run: [RtHeadG.rt_gz_head] (two steps to TYPE),
    [BsAsmW.bs_walkW], the gzip trailer ([Q6TailPosW] / [Q6TailPos7] at RT's flush by [zr_loop_ctx]); the call by
    [RtRun.rt_run_close]; the states after the last TYPE by [RtTail]. *)

From Stdlib Require Import ZArith List Lia Bool.
Import ListNotations.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.PngModel Require Import
  Base.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.PngModel Require Import
  Checksum.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.PngModel Require Import
  Chunk.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.PngModel Require Import
  Bits.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.PngModel Require Import
  BwStream.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.PngModel Require Import
  ZBitsIn.
Require Import
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.Spec.PngModel.InflateFast.
Require Import
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.Spec.PngModel.Inflate.
Require Import
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.DeclIface.
Require Import
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZRepro.
Require Import
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZReproL0E.
Require Import
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZReproL0C.
Require Import
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZReproQ6I.
Require Import
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.Q6AsmSupport.
Require Import
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.GtInfTotal.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees Require Decapp.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.Q6TailPos.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.W2Stream.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees Require GtCrcChunk.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZReproQ6A.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZReproQ6W.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.J1Frame.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.RtGlueIface.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.I3Init.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.I3Top.
Require Import
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.I3bL1.RtEntry.
Require Import
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.I3bL1.Seg.
Require Import
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.I3bL1.BsAsmW.
Require Import
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.I3bL1.RtHeadZ.
Require Import
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.I3bL1.RtHeadG.
Require Import
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.I3bL1.RtTail.
Require Import
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.I3bL1.RtTailOb.
Require Import
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.I3bL1.RtRun.
Require Import
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.I3bL1.RtInit.
Require Import
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.I3bL1.J1Strict.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.I3bL1 Require Import
  DecBytes.
Require Import
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.I3bL1.RtTopZ.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.I3bL1.Q6TailPosW.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.I3bL1.Q6TailPos7.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.Q6AsmSupport14.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.Spec.PngModel.Inflate14.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.Spec.PngModel.Inflate14Iter.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZRepro14.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZReproL0E14.                                    

Local Open Scope Z_scope.

Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Lemma brn_stream : forall pre rest, br_stream (BRn (pre ++ rest) (zlen pre)) = bytes_bits rest.
Proof.
  intros pre rest. unfold BRn.
  replace (zlen (pre ++ rest) - zlen pre) with (zlen rest) by (rewrite zlen_app; lia).
  exact (zr_br_stream_at pre rest 0).
Qed.

(* GtDecPump's lemma, restated: GtDecPump pulls ZRRawShell, which this file does not need *)
Lemma zlen_ob_slice : forall o n, 0 <= n -> zlen (ob_slice o 0 n) = n.
Proof. intros o n Hn. unfold ob_slice, zlen. rewrite length_map, length_seq. lia. Qed.

Lemma le32_bytes : forall v, Forall (fun b => 0 <= b < 256) (zr_le32 v).
Proof.
  intro v. unfold zr_le32.
  repeat constructor; apply Q6TailPosW.land255_range.
Qed.

(** P6b R3 (pc-inflate           ): the gzip trailer's ISIZE is |X| mod 2^32 (RFC 1952; the model's LENGTH check
    reads Z.land h_total 0xffffffff). zr_le32 reads only the low 32 bits, so the trailer bytes of |X| are those of
    |X| mod 2^32, at every size. *)
Lemma land255_shiftr_mod32 : forall v k, 0 <= k -> k + 8 <= 32 ->
  Z.land (Z.shiftr (v mod 2 ^ 32) k) 255 = Z.land (Z.shiftr v k) 255.
Proof.
  intros v k Hk Hk8. apply Z.bits_inj'. intros i Hi.
  rewrite !Z.land_spec, !Z.shiftr_spec by lia.
  destruct (Z.lt_ge_cases i 8) as [Hl|Hg].
  - rewrite Z.mod_pow2_bits_low by lia. reflexivity.
  - change 255 with (Z.ones 8). rewrite Z.ones_spec_high by lia. rewrite !Bool.andb_false_r. reflexivity.
Qed.

Lemma zr_le32_mod32 : forall v, zr_le32 (v mod 2 ^ 32) = zr_le32 v.
Proof.
  intros v. unfold zr_le32.
  pose proof (land255_shiftr_mod32 v 0 ltac:(lia) ltac:(lia)) as E0. rewrite !Z.shiftr_0_r in E0.
  rewrite E0, (land255_shiftr_mod32 v 8), (land255_shiftr_mod32 v 16), (land255_shiftr_mod32 v 24) by lia.
  reflexivity.
Qed.

Theorem rt_top_gz : forall w enc X iwb,
  J1Frame J1Gzip w enc X -> RtGlueIface.rt_iwb_ok J1Gzip w iwb -> ZIface.zlength enc <= (rt_bud - 6) ->
  forall n, ZIface.zlength X <= n < 2 ^ 64 ->
  exists s' z', ZRepro14.zr_inf_call14 0 (I3Top.rt_stW iwb) (I3Top.rt_zW iwb) enc n
                = Some (Z_STREAM_END, ZIface.zlength enc, s', z', X)
    /\ RtDistW2 (2 ^ j1_weff w) (inf_ctx (I3Top.rt_argsW iwb enc n)) (inf_st0 (I3Top.rt_argsW iwb enc n)).
Proof.
  intros w enc X iwb HJ Hiwb Henc n Hn.
  destruct HJ as (Hwin & HZ).
  destruct HZ as (hd & body & HFr & Hl & Hhd & HBody).
  set (CRCV := crc32_z zr_crc_init false 0 X) in HFr.
  set (TRL := zr_le32 CRCV ++ zr_le32 (zlen X)).
  set (REST := body ++ TRL).
  assert (HFr' : enc = gzenc hd REST) by (rewrite HFr; reflexivity).
  clear HFr.
  set (W := 2 ^ j1_weff w).
  pose proof (j1_weff_range J1Gzip w Hwin) as [Hweff Hw8].
  assert (HW15 : W <= 2 ^ 15) by (apply Z.pow_le_mono_r; lia).
  change (2 ^ 15) with 32768 in HW15.
  assert (HW0 : 0 <= W) by (apply Z.pow_nonneg; lia).
  assert (HWr : 0 <= W <= (rt_bud - 1)) by lia.
  pose proof (rt_iwb_iwb_ok J1Gzip w iwb Hwin Hiwb) as Hok.
  pose proof (rt_stW_fields iwb Hok) as (Fm & Fh & Fb & Fwr & Fwb & Fl & Ft & Fwh & Fws & Fsn & Fo).
  (* bytes and lengths *)
  pose proof HBody as (HBy & (remx & HDX & _) & _).
  pose proof (dec_stream_rem_bytes _ X remx HDX) as HXb.
  assert (HBenc : Forall (fun b => 0 <= b < 256) enc).
  { rewrite HFr'. unfold gzenc, REST, TRL.
    apply Forall_app. split; [repeat constructor; lia|].
    apply Forall_app. split; [exact Hhd|].
    apply Forall_app. split; [exact HBy|].
    apply Forall_app. split; apply le32_bytes. }
  assert (Henc' : zlen enc <= (rt_bud - 6)) by exact Henc.
  assert (Hlen10 : zlen enc = 10 + zlen REST) by (rewrite HFr'; exact (gzenc_len hd REST Hl)).
  assert (HR0 : 0 <= zlen REST) by (unfold zlen; lia).
  assert (HXn : zlen X <= n) by exact (proj1 Hn).
  assert (HX0 : 0 <= zlen X) by (unfold zlen; lia).
  assert (Hn' : 0 <= n <= (rt_bud - 1)) by lia.
  (* the wrap *)
  assert (Hwr : h_wrap (s_hdr (I3Top.rt_stW iwb)) = 6 \/ h_wrap (s_hdr (I3Top.rt_stW iwb)) = 7).
  { rewrite Fwr. unfold RtGlueIface.rt_iwb_ok in Hiwb.
    destruct Hiwb as [E|[E|[E|E]]].
    - left. exact (proj1 (iw_class iwb 1 ltac:(lia) ltac:(lia))).
    - left. exact (proj1 (iw_class iwb 1 ltac:(lia) ltac:(lia))).
    - right. exact (proj1 (iw_class iwb 2 ltac:(lia) ltac:(lia))).
    - right. exact (proj1 (iw_class iwb 2 ltac:(lia) ltac:(lia))). }
  (* the start *)
  set (c := inf_ctx (I3Top.rt_argsW iwb enc n)).
  set (q0 := inf_st0 (I3Top.rt_argsW iwb enc n)).
  assert (Hq0 : q0 = q0r (I3Top.rt_stW iwb) (I3Top.rt_zW iwb) enc n).
  { unfold q0. rewrite (I3Top.rt_q0_eqW iwb enc n Hok). reflexivity. }
  assert (Hc : zr_cflush_ok c) by exact (rt_ctx_ok iwb enc n).
  (* the header: two steps to TYPE *)
  destruct (rt_gz_head c (I3Top.rt_stW iwb) (I3Top.rt_zW iwb) hd REST n Fm Hwr Hl)
    as (q1 & q2 & S1 & M1 & K1 & S2 & M2 & B2 & F2 & C2 & K2).
  rewrite <- HFr' in S1, K1, B2, K2.
  destruct K1 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Of1).
  destruct K2 as (O2 & I2 & Out2 & R2 & Wr2 & L2 & T2 & Wh2 & Ws2 & Sn2 & Of2).
  cbn [q0r q_ob q_in q_out q_ret q_st] in O2, I2, Out2, R2, Wr2, L2, T2, Wh2, Ws2, Sn2, Of2, Of1.
  assert (HI1 : inf_iter14 1 c q0 = Some q1) by (apply inf_iter14_one; rewrite Hq0; exact S1).
  assert (HI2 : inf_iter14 2 c q0 = Some q2).
  { rewrite Hq0. cbn [inf_iter14]. rewrite S1. cbv beta iota. rewrite S2. reflexivity. }
  (* the body *)
  assert (EST : br_stream (q_br q2) = bytes_bits body ++ bytes_bits TRL).
  { rewrite B2, HFr'.
    replace (gzenc hd REST) with (([31; 139; 8; 0] ++ hd) ++ REST) by (unfold gzenc; rewrite app_assoc; reflexivity).
    replace 10 with (zlen ([31; 139; 8; 0] ++ hd)) by (unfold zlen; rewrite length_app, Hl; reflexivity).
    rewrite brn_stream. unfold REST. apply Q6TailPosW.bytes_bits_app. }
  assert (EOS : ob_slice (q_ob q2) 0 (o_put (q_ob q2)) = []) by (rewrite O2; reflexivity).
  destruct (j1_body_strict w body X (bytes_bits TRL) HBody (Decapp.bytes_bits_mod8 _))
    as (rem & Hrem8 & HDS & HBKS).
  assert (Hentry2 : zr_body_entry q2).
  { unfold zr_body_entry.
    refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _)))))))))).
    - rewrite B2. unfold BRn, br_wf. cbn [br_bits br_hold br_have br_in].
      refine (conj _ (conj _ (conj _ _))); [lia | change (Z.shiftl 1 0) with 1; lia | lia |].
      exact (zlist_bytes enc HBenc).
    - rewrite O2. cbn. lia.
    - rewrite O2. cbn. lia.
    - rewrite Out2, O2. cbn. lia.
    - rewrite Out2. lia.
    - rewrite Wh2, Fwh. reflexivity.
    - rewrite Sn2, Fsn. discriminate.
    - rewrite R2. reflexivity.
    - rewrite L2, Fl. reflexivity.
    - apply zr_haligned_bits0. rewrite B2. reflexivity.
    - rewrite B2. unfold BRn. cbn [br_have br_bits]. change (0 / 8) with 0. lia. }
  destruct (bs_walkW (S (length (br_stream (q_br q2)))) (S (length (bytes_bits body)))
              (S (length (bytes_bits body))) c q2 X (rem ++ bytes_bits TRL) W Hc
              (Nat.lt_succ_diag_r _) Hentry2 M2
              ltac:(rewrite EST, EOS; exact HDS)
              ltac:(rewrite Out2; exact HXn)
              ltac:(rewrite Of2, Fo; exact HW0)
              ltac:(rewrite EST, EOS; exact HBKS)
              HWr)
    as (k & q' & HI & Hrem & HS & Hwf' & Hop' & Hol' & Hsum & Hm' & Hl' & Hr' & Hin' & Hout' & Hwr' & Hfl'
        & Hws' & Hwh' & Hsn' & Hha' & Hbud' & Hck' & Htot' & HSeg & HoW').
  (* the trailer *)
  assert (HCRC : 0 <= CRCV < 4294967296).
  { unfold CRCV, zr_crc_init.
    change (crc32_z (crc32_z 0 true 0 []) false 0 X) with (crc32_z_at (crc32_z 0 true 0 []) 0 X).
    apply GtCrcChunk.crc32_z_at_val.
    intros b Hb. unfold zbytes in HXb. rewrite Forall_forall in HXb. exact (HXb b Hb). }
  (* P6b R3: ISIZE = |X| mod 2^32 at every size (was |X| < 2^32) *)
  assert (HISZ : 0 <= zlen X mod 2 ^ 32 < 4294967296)
    by (change 4294967296 with (2 ^ 32); apply Z.mod_pos_bound; lia).
  assert (HremI : br_stream (q_br q') = rem ++ bytes_bits (zr_le32 CRCV ++ zr_le32 (zlen X mod 2 ^ 32)))
    by (rewrite zr_le32_mod32; exact Hrem).
  assert (Hput : o_put (q_ob q') = zlen X).
  { rewrite <- HS. rewrite zlen_ob_slice; [reflexivity | exact Hop']. }
  assert (Htie : q_out q' = o_put (q_ob q') + o_left (q_ob q')) by (rewrite Hout', Hsum, Out2, O2; cbn; lia).
  assert (Hfl8 : h_flags (s_hdr (q_st q')) = 8) by (rewrite Hfl', F2; reflexivity).
  assert (Hval : crc32_z (h_check (s_hdr (q_st q'))) false 0 (ob_slice (q_ob q') 0 (o_put (q_ob q'))) = CRCV).
  { rewrite Hck', C2, HS. unfold CRCV, zr_crc_init. reflexivity. }
  assert (Hnil : crc32_z (h_check (s_hdr (q_st q'))) false 0 [] = h_check (s_hdr (q_st q'))).
  { rewrite Hck', C2. apply Q6TailPos.crc32_z_nil_fix. change (crc32_z 0 true 0 []) with 0. lia. }
  assert (Hisz : Z.land (h_total (s_hdr (q_st q')) + o_put (q_ob q')) 4294967295 = zlen X mod 2 ^ 32).
  { rewrite Htot', T2, Ft, Hput. replace (0 + zlen X) with (zlen X) by lia.
    change 4294967295 with (Z.ones 32). rewrite Z.land_ones by lia. reflexivity. }
  assert (HT : exists m q'', inf_loop14 m zr_ic q' = Some (InfLeave q'') /\ q_ret q'' = Z_STREAM_END
                             /\ br_have (q_br q'') = 0).
  { rewrite Wr2 in Hwr'. destruct Hwr as [E6|E7].
    - destruct (Q6TailPosW.zr_gz_tail_posW q' rem CRCV (zlen X mod 2 ^ 32) ltac:(rewrite Hwr'; exact E6) Hfl8 Hm' Hl' Hwf'
                  Hha' Htie HremI Hrem8 HCRC HISZ Hval Hnil Hisz) as (m & q'' & HL & Hret & _ & _ & Hhv).
      exists m, q''. split; [exact HL|]. split; [exact Hret | exact Hhv].
    - destruct (Q6TailPos7.zr_gz_tail_pos7 q' rem CRCV (zlen X mod 2 ^ 32) ltac:(rewrite Hwr'; exact E7) Hfl8 Hm' Hl' Hwf'
                  Hha' Htie HremI Hrem8 HCRC HISZ Hval Hnil Hisz) as (m & q'' & HL & Hret & _ & _ & Hhv).
      exists m, q''. split; [exact HL|]. split; [exact Hret | exact Hhv]. }
  destruct HT as (m & q'' & HLm & Hret'' & Hhave'').
  assert (HLc : inf_loop14 m c q' = Some (InfLeave q'')) by (rewrite (zr_loop_ctx14 c zr_ic m q' Hc zr_ic_ok); exact HLm).
  (* the run *)
  assert (HIall : inf_iter14 (2 + k) c q0 = Some q') by (rewrite (inf_iter14_add 2 k c q0 q2 HI2); exact HI).
  pose proof (zr_iterloop_compose14 (2 + k) c q0 q' m _ HIall HLc) as HC.
  pose proof (tail_from_type_ob c m q' q'' Hc Hm' Hl' HLc) as HOB.
  destruct (rt_run_close iwb enc n (2 + k + m) q'' X Hok HBenc Henc' Hn' HC Hret'' Hhave''
              ltac:(rewrite HOB; exact HS)) as (s' & z' & Hcall).
  exists s', z'. split; [exact Hcall|].
  (* RtDistW2 *)
  destruct (type_last_step c q' Hc Hm' Hl') as (qC & ESC & MC & OC).
  assert (G0 : GoodW W c q0).
  { apply goodw_plain; rewrite Hq0; cbn [q0r q_st]; [rewrite Fo; exact HW0| | | | |]; rewrite Fm; discriminate. }
  assert (G1 : GoodW W c q1).
  { apply goodw_plain; [rewrite Of1, Fo; exact HW0| | | | |]; rewrite M1; discriminate. }
  apply (rtdist_from_tail W c q0 (2 + k) q' qC).
  - exact (segw_app W c q0 2 q2 k (segw_two W c q0 q1 G0 HI1 G1) HI2 HSeg).
  - exact HIall.
  - apply goodw_plain; [exact HoW'| | | | |]; rewrite Hm'; discriminate.
  - exact ESC.
  - apply (tail_good W c qC); [left; exact MC | rewrite OC; exact HoW'].
Qed.

End RtBudS.
