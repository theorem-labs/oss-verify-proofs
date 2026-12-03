(* UB twin of                (pc-inflate           , I4d E1 measuring pass,                        ): Requires and qualified paths of link 1's model-dependent modules point at their UB twins. *)
(* P4 merged UB world (pc-inflate           ,                     ): live references to the other side's twins re-pointed. *)
(** * I3bL1.RtTopZ — link 1 r3 for a zlib stream (              ,           ;        I3b link 1). NEW.

    [rt_top_zl]: at every windowBits the harness agreement allows for zlib (wrap 5, or 7 auto-detect; window 0 or at
    least the stream's), RT's one call over a J1 zlib stream at any room n with |X| <= n < 2^31 returns
    (Z_STREAM_END, |enc|, _, _, X), and every state its loop reaches satisfies RtDistW2 at 2 ^ j1_weff w.
    Run: [RtHeadZ.rt_zl_head] (one step to TYPE), [BsAsmW.bs_walkW] (the blocks, with SegW), the zlib trailer
    ([Q6TailPosW] / [Q6TailPos7], moved to RT's flush by [zr_loop_ctx]); the call by [RtRun.rt_run_close]; the states
    after the last TYPE by [RtTail]. *)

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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees Require Import
  GtAdlerChunk.
Require Import
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.GtInfTotal.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees Require Decapp.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.Q6TailPos.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.W2Stream.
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
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.I3bL1.Q6TailPosW.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.I3bL1.Q6TailPos7.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.Q6AsmSupport14.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.Spec.PngModel.Inflate14.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.Spec.PngModel.Inflate14Iter.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZRepro14.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZReproL0E14.                                    

Import SymbolIdDeclIface.
Local Open Scope Z_scope.

Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Lemma u8_byte : forall x, 0 <= u8 x < 256.
Proof. intro x. unfold u8. apply Z.mod_pos_bound. lia. Qed.

Lemma rt_ctx_ok : forall iwb enc n, zr_cflush_ok (inf_ctx (I3Top.rt_argsW iwb enc n)).
Proof.
  intros iwb enc n.
  assert (Hfl : n_flush (inf_ctx (I3Top.rt_argsW iwb enc n)) = 0) by reflexivity.
  unfold zr_cflush_ok. rewrite Hfl. unfold Z_BLOCK, Z_TREES. split; lia.
Qed.

Lemma zr_ic_ok : zr_cflush_ok zr_ic.
Proof. unfold zr_cflush_ok, zr_ic. cbn [n_flush]. unfold Z_FINISH, Z_BLOCK, Z_TREES. split; lia. Qed.

Lemma adler_range : forall X, zbytes X -> 0 <= adler32_z adler_init false X < 4294967296.
Proof.
  intros X HX. unfold adler_init.
  assert (HV : AdVal (adler32_z (adler32_z 0 true []) false X)).
  { apply adval_step; [exact adval_init|].
    split; [| intro K; discriminate K].
    intros b Hb. unfold zbytes in HX. rewrite Forall_forall in HX. exact (HX b Hb). }
  exact (proj2 HV).
Qed.

Theorem rt_top_zl : forall w enc X iwb,
  J1Frame J1Zlib w enc X -> RtGlueIface.rt_iwb_ok J1Zlib w iwb -> ZIface.zlength enc <= (rt_bud - 6) ->
  forall n, ZIface.zlength X <= n < 2 ^ 64 ->
  exists s' z', ZRepro14.zr_inf_call14 0 (I3Top.rt_stW iwb) (I3Top.rt_zW iwb) enc n
                = Some (Z_STREAM_END, ZIface.zlength enc, s', z', X)
    /\ RtDistW2 (2 ^ j1_weff w) (inf_ctx (I3Top.rt_argsW iwb enc n)) (inf_st0 (I3Top.rt_argsW iwb enc n)).
Proof.
  intros w enc X iwb HJ Hiwb Henc n Hn.
  destruct HJ as (Hwin & HZ).
  destruct HZ as (b0 & b1 & body & ad & HFr & Hb0 & Hb1 & HOK & Hcinfo & HBody & HTr).
  unfold ZlibFramed in HFr. unfold TrailerMatchesPayload in HTr.
  set (REST := body ++ be32 ad) in HFr.
  set (W := 2 ^ j1_weff w).
  pose proof (j1_weff_range J1Zlib w Hwin) as [Hweff Hw8].
  assert (HW15 : W <= 2 ^ 15) by (apply Z.pow_le_mono_r; lia).
  change (2 ^ 15) with 32768 in HW15.
  assert (HW0 : 0 <= W) by (apply Z.pow_nonneg; lia).
  assert (HWr : 0 <= W <= (rt_bud - 1)) by lia.
  pose proof (rt_iwb_iwb_ok J1Zlib w iwb Hwin Hiwb) as Hok.
  pose proof (rt_stW_fields iwb Hok) as (Fm & Fh & Fb & Fwr & Fwb & Fl & Ft & Fwh & Fws & Fsn & Fo).
  (* bytes *)
  pose proof HBody as (HBy & (remx & HDX & _) & _).
  pose proof (dec_stream_rem_bytes _ X remx HDX) as HXb.
  assert (HBenc : Forall (fun b => 0 <= b < 256) enc).
  { rewrite HFr. unfold REST. apply Forall_app. split; [constructor; [exact Hb0 | constructor; [exact Hb1 | constructor]]|].
    apply Forall_app. split; [exact HBy|].
    unfold be32. repeat constructor; apply u8_byte. }
  assert (Henc' : zlen enc <= (rt_bud - 6)) by exact Henc.
  assert (Hlen2 : zlen enc = 2 + zlen REST) by (rewrite HFr, zlen_app; reflexivity).
  assert (HR0 : 0 <= zlen REST) by (unfold zlen; lia).
  assert (HXn : zlen X <= n) by exact (proj1 Hn).
  assert (Hn' : 0 <= n <= (rt_bud - 1)) by (assert (0 <= zlen X) by (unfold zlen; lia); lia).
  (* the window cases *)
  assert (HWW : (h_wrap (s_hdr (I3Top.rt_stW iwb)) = 5 \/ h_wrap (s_hdr (I3Top.rt_stW iwb)) = 7)
                /\ (w_wbits (s_win (I3Top.rt_stW iwb)) = 0
                    \/ Z.shiftr b0 4 + 8 <= w_wbits (s_win (I3Top.rt_stW iwb)) <= 15)).
  { rewrite Fwr, Fwb.
    assert (Hu : u8 b0 = b0) by (unfold u8; apply Z.mod_small; lia). rewrite Hu in Hcinfo.
    unfold RtGlueIface.rt_iwb_ok in Hiwb.
    destruct Hiwb as [E|[E|[E|E]]].
    - destruct (iw_class iwb 0 ltac:(lia) ltac:(lia)) as [A B]. rewrite A, B. split; [left; lia | left; lia].
    - destruct (iw_class iwb 0 ltac:(lia) ltac:(lia)) as [A B]. rewrite A, B. split; [left; lia | right; lia].
    - destruct (iw_class iwb 2 ltac:(lia) ltac:(lia)) as [A B]. rewrite A, B. split; [right; lia | left; lia].
    - destruct (iw_class iwb 2 ltac:(lia) ltac:(lia)) as [A B]. rewrite A, B. split; [right; lia | right; lia]. }
  destruct HWW as [Hwr Hwb].
  (* the start *)
  set (c := inf_ctx (I3Top.rt_argsW iwb enc n)).
  set (q0 := inf_st0 (I3Top.rt_argsW iwb enc n)).
  assert (Hq0 : q0 = q0r (I3Top.rt_stW iwb) (I3Top.rt_zW iwb) enc n).
  { unfold q0. rewrite (I3Top.rt_q0_eqW iwb enc n Hok). reflexivity. }
  assert (Hc : zr_cflush_ok c) by exact (rt_ctx_ok iwb enc n).
  (* the header: one step to TYPE *)
  destruct (rt_zl_head c (I3Top.rt_stW iwb) (I3Top.rt_zW iwb) b0 b1 REST n Fm Fh Fb Hwr Hwb Hb0 Hb1 HOK)
    as (q1 & S1 & M1 & B1 & O1 & I1 & Out1 & R1 & Wr1 & Fl1 & Ck1 & L1 & T1 & Wh1 & Ws1 & Sn1 & Of1).
  rewrite <- HFr in S1, B1.
  assert (HI1 : inf_iter14 1 c q0 = Some q1) by (apply inf_iter14_one; rewrite Hq0; exact S1).
  (* the body *)
  assert (EST : br_stream (q_br q1) = bytes_bits body ++ bytes_bits (be32 ad)).
  { rewrite B1, HFr. transitivity (bytes_bits REST); [exact (zr_br_stream_at [b0; b1] REST 0)|].
    unfold REST. apply Q6TailPosW.bytes_bits_app. }
  assert (EOS : ob_slice (q_ob q1) 0 (o_put (q_ob q1)) = []) by (rewrite O1; reflexivity).
  destruct (j1_body_strict w body X (bytes_bits (be32 ad)) HBody (Decapp.bytes_bits_mod8 _))
    as (rem & Hrem8 & HDS & HBKS).
  assert (Hentry1 : zr_body_entry q1).
  { unfold zr_body_entry.
    refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _)))))))))).
    - rewrite B1. unfold br_wf. cbn [br_bits br_hold br_have br_in].
      refine (conj _ (conj _ (conj _ _))); [lia | change (Z.shiftl 1 0) with 1; lia | lia |].
      exact (zlist_bytes enc HBenc).
    - rewrite O1. cbn. lia.
    - rewrite O1. cbn. lia.
    - rewrite Out1, O1. cbn. lia.
    - rewrite Out1. lia.
    - rewrite Wh1, Fwh. reflexivity.
    - rewrite Sn1, Fsn. discriminate.
    - rewrite R1. reflexivity.
    - rewrite L1, Fl. reflexivity.
    - apply zr_haligned_bits0. rewrite B1. reflexivity.
    - rewrite B1. cbn [br_have br_bits]. change (0 / 8) with 0. lia. }
  destruct (bs_walkW (S (length (br_stream (q_br q1)))) (S (length (bytes_bits body)))
              (S (length (bytes_bits body))) c q1 X (rem ++ bytes_bits (be32 ad)) W Hc
              (Nat.lt_succ_diag_r _) Hentry1 M1
              ltac:(rewrite EST, EOS; exact HDS)
              ltac:(rewrite Out1; exact HXn)
              ltac:(rewrite Of1, Fo; exact HW0)
              ltac:(rewrite EST, EOS; exact HBKS)
              HWr)
    as (k & q' & HI & Hrem & HS & Hwf' & Hop' & Hol' & Hsum & Hm' & Hl' & Hr' & Hin' & Hout' & Hwr' & Hfl'
        & Hws' & Hwh' & Hsn' & Hha' & Hbud' & Hck' & Htot' & HSeg & HoW').
  (* the trailer *)
  assert (HAD : 0 <= ad < 4294967296) by (rewrite HTr; exact (adler_range X HXb)).
  assert (Htie : q_out q' = o_put (q_ob q') + o_left (q_ob q')) by (rewrite Hout', Hsum, Out1, O1; cbn; lia).
  assert (Hfl0 : h_flags (s_hdr (q_st q')) = 0) by (rewrite Hfl', Fl1; reflexivity).
  assert (Hval : upd_check (h_flags (s_hdr (q_st q'))) (h_check (s_hdr (q_st q')))
                   (ob_slice (q_ob q') 0 (o_put (q_ob q'))) = ad).
  { rewrite Hfl0, Hck', Ck1, HS. unfold upd_check. change (0 =? 0) with true. cbv iota.
    rewrite HTr. unfold adler_init. reflexivity. }
  assert (Hnil : upd_check (h_flags (s_hdr (q_st q'))) (h_check (s_hdr (q_st q'))) []
                 = h_check (s_hdr (q_st q'))).
  { rewrite Hfl0, Hck', Ck1. unfold upd_check. change (0 =? 0) with true. cbv iota.
    exact (Q6TailPos.adler32_z_nil_fix _ adval_init). }
  assert (HT : exists m q'', inf_loop14 m zr_ic q' = Some (InfLeave q'') /\ q_ret q'' = Z_STREAM_END
                             /\ br_have (q_br q'') = 0).
  { rewrite Wr1 in Hwr'. destruct Hwr as [E5|E7].
    - destruct (Q6TailPosW.zr_zl_tail_posW q' rem ad ltac:(rewrite Hwr'; exact E5) Hfl0 Hm' Hl' Hwf' Hha'
                  Htie Hrem Hrem8 HAD Hval Hnil) as (m & q'' & HL & Hret & _ & _ & Hhv).
      exists m, q''. split; [exact HL|]. split; [exact Hret | exact Hhv].
    - destruct (Q6TailPos7.zr_zl_tail_pos7 q' rem ad ltac:(rewrite Hwr'; exact E7) Hfl0 Hm' Hl' Hwf' Hha'
                  Htie Hrem Hrem8 HAD Hval Hnil) as (m & q'' & HL & Hret & _ & _ & Hhv).
      exists m, q''. split; [exact HL|]. split; [exact Hret | exact Hhv]. }
  destruct HT as (m & q'' & HLm & Hret'' & Hhave'').
  assert (HLc : inf_loop14 m c q' = Some (InfLeave q'')) by (rewrite (zr_loop_ctx14 c zr_ic m q' Hc zr_ic_ok); exact HLm).
  (* the run *)
  assert (HIall : inf_iter14 (1 + k) c q0 = Some q') by (rewrite (inf_iter14_add 1 k c q0 q1 HI1); exact HI).
  pose proof (zr_iterloop_compose14 (1 + k) c q0 q' m _ HIall HLc) as HC.
  pose proof (tail_from_type_ob c m q' q'' Hc Hm' Hl' HLc) as HOB.
  destruct (rt_run_close iwb enc n (1 + k + m) q'' X Hok HBenc Henc' Hn' HC Hret'' Hhave''
              ltac:(rewrite HOB; exact HS)) as (s' & z' & Hcall).
  exists s', z'. split; [exact Hcall|].
  (* RtDistW2 *)
  destruct (type_last_step c q' Hc Hm' Hl') as (qC & ESC & MC & OC).
  assert (G0 : GoodW W c q0).
  { apply goodw_plain; rewrite Hq0; cbn [q0r q_st]; [rewrite Fo; exact HW0| | | | |]; rewrite Fm; discriminate. }
  apply (rtdist_from_tail W c q0 (1 + k) q' qC).
  - exact (segw_app W c q0 1 q1 k (segw_one W c q0 G0) HI1 HSeg).
  - exact HIall.
  - apply goodw_plain; [exact HoW'| | | | |]; rewrite Hm'; discriminate.
  - exact ESC.
  - apply (tail_good W c qC); [left; exact MC | rewrite OC; exact HoW'].
Qed.

End RtBudS.
