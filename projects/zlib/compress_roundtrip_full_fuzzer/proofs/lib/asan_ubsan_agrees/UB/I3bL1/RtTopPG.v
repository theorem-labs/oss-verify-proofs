(* U twin of                 (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(** * I3bL1.RtTopPG — piece (b) of IH3 (iii): RT's run on a flush-point prefix of a gzip stream, up to the stall
    (pc-inflate,           ;       ). The gzip twin of                 the header in two steps (RtHeadG.rt_gz_head,
    as RtTopG), the m blocks before the flush point (BsPreW.bs_walkPW), the mark prefix left at TYPE; link 1's
    RtDistW2 at 2 ^ j1_weff w (RtFlushD.rt_stall_dist). *)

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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.PngModel Require Import
  DeflateSpec.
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees Require Import
  Gap7Strict.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees Require Decapp.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.Q6TailPos.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZReproQ6A.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZReproQ6W.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.J1Frame.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.J1FrameE2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.Z2FpS.   (*          UB twin *)
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.RtGlueIface.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.I3Init.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.I3Top.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.Z2IH4b.   (*          UB twin *)
Require Import
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.I3bL1.RtEntry.
Require Import
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.I3bL1.Seg.
Require Import
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.I3bL1.BsPreW.
Require Import
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.I3bL1.RtHeadZ.
Require Import
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.I3bL1.RtHeadG.
Require Import
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.I3bL1.RtTail.
Require Import
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.I3bL1.RtRun.
Require Import
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.I3bL1.RtInit.
Require Import
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.I3bL1.J1Strict.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.I3bL1 Require Import
  DecBytes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees Require Import UB.Spec.PngModel.Inflate14 UB.Spec.PngModel.Inflate14Iter.                                    

Require Import
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.I3bL1.RtRunOK.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.I3bL1.RtStall3.   (*          UB twin *)
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.I3bL1.RtTopZ.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.I3bL1.RtTopG.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.I3bL1.Q6TailPosW.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.I3bL1.RtTopPZ.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.I3bL1.RtFlushD.
Import SymbolIdDeclIface.
Local Open Scope Z_scope.

Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Lemma firstn_gz : forall hd rest n, length hd = 6%nat -> (10 <= n)%nat ->
  firstn n (gzenc hd rest) = gzenc hd (firstn (n - 10) rest).
Proof.
  intros hd rest n Hl Hn. unfold gzenc. rewrite app_assoc, app_assoc.
  assert (L : length ([31; 139; 8; 0] ++ hd) = 10%nat) by (rewrite length_app, Hl; reflexivity).
  rewrite firstn_app, L, firstn_all2 by lia. reflexivity.
Qed.

Theorem rt_flush_gz_run : forall w enc X iwb n B T m j Xk,
  J1Frame J1Gzip w enc X -> RtGlueIface.rt_iwb_ok J1Gzip w iwb -> ZIface.zlength enc <= (rt_bud - 6) ->
  (10 <= n)%nat ->
  bytes_bits (firstn (n - 10) (skipn 10 enc)) = B ++ T -> dec_nb m (B ++ T) [] = Some (T, Xk) ->
  (j <= 10)%nat -> T = firstn j mark ->
  forall room, ZIface.zlength Xk <= room < 2 ^ 64 ->
  exists k q' j', inf_iter14 k (inf_ctx (I3Top.rt_argsW iwb (firstn n enc) room))
                      (inf_st0 (I3Top.rt_argsW iwb (firstn n enc) room)) = Some q'
    /\ h_mode (s_hdr (q_st q')) = M_TYPE /\ h_last (s_hdr (q_st q')) = 0 /\ br_wf (q_br q')
    /\ br_stream (q_br q') = firstn j' mark /\ (j' <= 9)%nat
    /\ ob_slice (q_ob q') 0 (o_put (q_ob q')) = Xk /\ q_ret q' = Z_OK
    /\ RtDistW2 (2 ^ j1_weff w) (inf_ctx (I3Top.rt_argsW iwb (firstn n enc) room))
         (inf_st0 (I3Top.rt_argsW iwb (firstn n enc) room)).
Proof.
  intros w enc X iwb n B T m j Xk HJ Hiwb Henc Hn10 Hbits Hnb Hj ET room Hroom.
  assert (HT10 : (length T <= 10)%nat) by (rewrite ET, length_firstn; cbn [length mark]; lia).
  destruct (fp_strict J1Gzip w enc X n Xk B T m HJ Hn10 Hbits Hnb HT10) as (HDS & HBK).
  destruct HJ as (Hwin & HZ).
  destruct HZ as (hd & body & HFr & Hl & Hhd & HBody).
  set (CRCV := crc32_z zr_crc_init false 0 X) in HFr.
  set (TRL := zr_le32 CRCV ++ zr_le32 (zlen X)).
  set (REST := body ++ TRL).
  assert (HFr0 : enc = gzenc hd REST) by (rewrite HFr; reflexivity).
  clear HFr.
  set (W := 2 ^ j1_weff w).
  pose proof (j1_weff_range J1Gzip w Hwin) as [Hweff Hw8].
  assert (HW15 : W <= 2 ^ 15) by (apply Z.pow_le_mono_r; lia).
  change (2 ^ 15) with 32768 in HW15.
  assert (HW0 : 0 <= W) by (apply Z.pow_nonneg; lia).
  assert (HWr : 0 <= W <= (rt_bud - 1)) by lia.
  pose proof (rt_iwb_iwb_ok J1Gzip w iwb Hwin Hiwb) as Hok.
  pose proof (rt_stW_fields iwb Hok) as (Fm & Fh & Fb & Fwr & Fwb & Fl & Ft & Fwh & Fws & Fsn & Fo).
  (* the prefix *)
  set (F := firstn n enc).
  set (REST' := firstn (n - 10) REST).
  assert (HFr' : F = gzenc hd REST') by (unfold F, REST'; rewrite HFr0; apply firstn_gz; [exact Hl | exact Hn10]).
  assert (HSk : skipn 10 enc = REST).
  { rewrite HFr0. unfold gzenc. rewrite app_assoc.
    assert (L : length ([31; 139; 8; 0] ++ hd) = 10%nat) by (rewrite length_app, Hl; reflexivity).
    rewrite skipn_app, L, Nat.sub_diag, skipn_all2 by lia. reflexivity. }
  rewrite HSk in Hbits. fold REST' in Hbits.
  (* bytes *)
  pose proof HBody as (HBy & (remx & HDX & _) & _).
  assert (HBenc : Forall (fun b => 0 <= b < 256) enc).
  { rewrite HFr0. unfold gzenc, REST, TRL.
    apply Forall_app. split; [repeat constructor; lia|].
    apply Forall_app. split; [exact Hhd|].
    apply Forall_app. split; [exact HBy|].
    apply Forall_app. split; apply RtTopG.le32_bytes. }
  assert (HBF : Forall (fun b => 0 <= b < 256) F).
  { unfold F. pose proof HBenc as HB2. rewrite <- (firstn_skipn n enc) in HB2.
    apply Forall_app in HB2 as [HB3 _]. exact HB3. }
  assert (HFlen : zlen F <= (rt_bud - 6)).
  { unfold F, zlen. rewrite length_firstn. unfold ZIface.zlength in Henc. lia. }
  assert (Hlen10 : zlen F = 10 + zlen REST') by (rewrite HFr'; exact (gzenc_len hd REST' Hl)).
  assert (HR0 : 0 <= zlen REST') by (unfold zlen; lia).
  assert (Hroom' : 0 <= room <= (rt_bud - 1)) by (pose proof (ZIface.zlength_nonneg Xk); lia).
  (* the wrap *)
  assert (Hwr : h_wrap (s_hdr (I3Top.rt_stW iwb)) = 6 \/ h_wrap (s_hdr (I3Top.rt_stW iwb)) = 7).
  { rewrite Fwr. unfold RtGlueIface.rt_iwb_ok in Hiwb.
    destruct Hiwb as [E|[E|[E|E]]].
    - left. exact (proj1 (iw_class iwb 1 ltac:(lia) ltac:(lia))).
    - left. exact (proj1 (iw_class iwb 1 ltac:(lia) ltac:(lia))).
    - right. exact (proj1 (iw_class iwb 2 ltac:(lia) ltac:(lia))).
    - right. exact (proj1 (iw_class iwb 2 ltac:(lia) ltac:(lia))). }
  (* the start *)
  set (c := inf_ctx (I3Top.rt_argsW iwb F room)).
  set (q0 := inf_st0 (I3Top.rt_argsW iwb F room)).
  assert (Hq0 : q0 = q0r (I3Top.rt_stW iwb) (I3Top.rt_zW iwb) F room).
  { unfold q0. rewrite (I3Top.rt_q0_eqW iwb F room Hok). reflexivity. }
  assert (Hc : zr_cflush_ok c) by exact (RtTopZ.rt_ctx_ok iwb F room).
  (* the header: two steps to TYPE *)
  destruct (rt_gz_head c (I3Top.rt_stW iwb) (I3Top.rt_zW iwb) hd REST' room Fm Hwr Hl)
    as (q1 & q2 & S1 & M1 & K1 & S2 & M2 & B2 & F2 & C2 & K2).
  rewrite <- HFr' in S1, K1, B2, K2.
  destruct K1 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Of1).
  destruct K2 as (O2 & I2 & Out2 & R2 & Wr2 & L2 & T2 & Wh2 & Ws2 & Sn2 & Of2).
  cbn [q0r q_ob q_in q_out q_ret q_st] in O2, I2, Out2, R2, Wr2, L2, T2, Wh2, Ws2, Sn2, Of2, Of1.
  assert (HI1 : inf_iter14 1 c q0 = Some q1) by (apply inf_iter14_one; rewrite Hq0; exact S1).
  assert (HI2 : inf_iter14 2 c q0 = Some q2).
  { rewrite Hq0. cbn [inf_iter14]. rewrite S1. cbv beta iota. rewrite S2. reflexivity. }
  assert (EST : br_stream (q_br q2) = B ++ T).
  { rewrite B2, HFr'.
    replace (gzenc hd REST') with (([31; 139; 8; 0] ++ hd) ++ REST') by (unfold gzenc; rewrite app_assoc; reflexivity).
    replace 10 with (zlen ([31; 139; 8; 0] ++ hd)) by (unfold zlen; rewrite length_app, Hl; reflexivity).
    rewrite RtTopG.brn_stream. exact Hbits. }
  assert (EOS : ob_slice (q_ob q2) 0 (o_put (q_ob q2)) = []) by (rewrite O2; reflexivity).
  assert (Hentry2 : zr_body_entry q2).
  { unfold zr_body_entry.
    refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _)))))))))).
    - rewrite B2. unfold BRn, br_wf. cbn [br_bits br_hold br_have br_in].
      refine (conj _ (conj _ (conj _ _))); [lia | change (Z.shiftl 1 0) with 1; lia | lia |].
      exact (zlist_bytes F HBF).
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
  (* the blocks before the stall: m' blocks, then the mark prefix T' (j' <= 9 bits) *)
  assert (Hcases : exists m' T' j', dec_nb_strict m' (B ++ T) [] = Some (T', Xk)
                     /\ blocks_ok_nb m' W (B ++ T) [] = true /\ (j' <= 9)%nat /\ T' = firstn j' mark).
  { destruct (Nat.eq_dec j 10) as [J10 | J10].
    - subst j. change (firstn 10 mark) with mark in ET. subst T.
      exists (S m), [], 0%nat.
      split; [exact (nb_strict_snoc m _ [] mark Xk Xk [] HDS (mark_strict Xk))|].
      split; [exact (nb_ok_snoc m W _ [] mark Xk Xk [] HDS HBK (mark_dec Xk) (mark_ok W))|].
      split; [lia | reflexivity].
    - exists m, T, j. split; [exact HDS|]. split; [exact HBK|]. split; [lia | exact ET]. }
  destruct Hcases as (m' & T' & j' & HDS' & HBK' & Hj' & ET').
  (* walk the m' blocks *)
  assert (Hwalk : exists k q', inf_iter14 k c q2 = Some q' /\ h_mode (s_hdr (q_st q')) = M_TYPE
                    /\ h_last (s_hdr (q_st q')) = 0 /\ br_wf (q_br q') /\ br_stream (q_br q') = T'
                    /\ ob_slice (q_ob q') 0 (o_put (q_ob q')) = Xk /\ q_ret q' = Z_OK
                    /\ SegW W c q2 k /\ u_offset (s_cur (q_st q')) <= W).
  { destruct m' as [|m0].
    - cbn [dec_nb_strict] in HDS'. injection HDS' as ET0 EX0.
      exists 0%nat, q2. split; [reflexivity|]. split; [exact M2|]. split; [rewrite L2, Fl; reflexivity|].
      split; [exact (proj1 Hentry2)|]. split; [rewrite EST; exact ET0|].
      split; [rewrite EOS; exact EX0|]. split; [exact R2|]. split; [exact (segw_nil W c q2)|].
      rewrite Of2, Fo. exact HW0.
    - assert (HXq : zlen Xk <= q_out q2) by (rewrite Out2; unfold ZIface.zlength in Hroom; unfold zlen; lia).
      destruct (bs_walkPW (S (length (br_stream (q_br q2)))) m0 c q2 Xk T' W Hc (Nat.lt_succ_diag_r _) Hentry2 M2
                  ltac:(rewrite EST, EOS; exact HDS') HXq ltac:(rewrite Of2, Fo; exact HW0)
                  ltac:(rewrite EST, EOS; exact HBK') HWr)
        as (k & q' & HI & Hrem & HS & Hwf' & Hop' & Hol' & Hsum & Hm' & Hl' & Hr' & Hin' & Hout' & Hwr' & Hfl'
            & Hws' & Hwh' & Hsn' & Hha' & Hbud' & Hck' & Htot' & HSeg & HoW').
      exists k, q'. split; [exact HI|]. split; [exact Hm'|]. split; [exact Hl'|]. split; [exact Hwf'|].
      split; [exact Hrem|]. split; [exact HS|]. split; [rewrite Hr'; exact R2|]. split; [exact HSeg | exact HoW']. }
  destruct Hwalk as (k & q' & HI & Hm' & Hl' & Hwf' & Hs' & Hx' & Hr' & HSeg & Ho').
  (* the run up to the stall *)
  assert (HIall : inf_iter14 (2 + k) c q0 = Some q') by (rewrite (inf_iter14_add 2 k c q0 q2 HI2); exact HI).
  assert (G0 : GoodW W c q0).
  { apply goodw_plain; rewrite Hq0; cbn [q0r q_st]; [rewrite Fo; exact HW0| | | | |]; rewrite Fm; discriminate. }
  assert (G1 : GoodW W c q1).
  { apply goodw_plain; [rewrite Of1, Fo; exact HW0| | | | |]; rewrite M1; discriminate. }
  assert (HD : RtDistW2 W c q0).
  { apply (rt_stall_dist W c q0 (2 + k) q' j' Hc (segw_app W c q0 2 q2 k (segw_two W c q0 q1 G0 HI1 G1) HI2 HSeg)
             HIall Hm' Hl' Hwf' ltac:(rewrite Hs'; exact ET') Hj' Ho'). }
  exists (2 + k)%nat, q', j'. split; [exact HIall|]. split; [exact Hm'|]. split; [exact Hl'|].
  split; [exact Hwf'|]. split; [rewrite Hs'; exact ET'|]. split; [exact Hj'|]. split; [exact Hx'|].
  split; [exact Hr' | exact HD].
Qed.

End RtBudS.
