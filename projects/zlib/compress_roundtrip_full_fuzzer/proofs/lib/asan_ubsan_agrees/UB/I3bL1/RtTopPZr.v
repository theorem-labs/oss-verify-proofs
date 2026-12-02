(* U twin of                  (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(** * I3bL1.RtTopPZr — piece (b4) of IH3 (iii): RT's run on a flush-point prefix of a zlib stream, up to the
    stall (pc-inflate,           ;       ). Made by                      from I3bL1/RtTopPZ.v (md5                                 ):
    the same proof, ending before the stall: k trips from the fresh handle reach TYPE with at most 9 bits of
    the mark left, the first t bytes of X out and ret Z_OK.
    Edited by hand after generation (b6,       ): the last conjunct is link 1's RtDistW2 at 2 ^ j1_weff w for
    the call (I3bL1/RtFlushD.rt_stall_dist over the walk's SegW). *)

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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.I3bL1.RtTopPZ.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.I3bL1.RtFlushD.
Import SymbolIdDeclIface.
Local Open Scope Z_scope.

Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Theorem rt_flush_zl_run : forall w enc X iwb n B T m j Xk,
  J1Frame J1Zlib w enc X -> RtGlueIface.rt_iwb_ok J1Zlib w iwb -> ZIface.zlength enc <= (rt_bud - 6) ->
  (2 <= n)%nat ->
  bytes_bits (firstn (n - 2) (skipn 2 enc)) = B ++ T -> dec_nb m (B ++ T) [] = Some (T, Xk) ->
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
  intros w enc X iwb n B T m j Xk HJ Hiwb Henc Hn2 Hbits Hnb Hj ET room Hroom.
  assert (HT10 : (length T <= 10)%nat) by (rewrite ET, length_firstn; cbn [length mark]; lia).
  destruct (fp_strict J1Zlib w enc X n Xk B T m HJ Hn2 Hbits Hnb HT10) as (HDS & HBK).
  destruct HJ as (Hwin & HZ).
  destruct HZ as (b0 & b1 & body & ad & HFr & Hb0 & Hb1 & HOK & Hcinfo & HBody & HTr).
  unfold ZlibFramed in HFr.
  set (REST := body ++ be32 ad) in HFr.
  set (W := 2 ^ j1_weff w).
  pose proof (j1_weff_range J1Zlib w Hwin) as [Hweff Hw8].
  assert (HW15 : W <= 2 ^ 15) by (apply Z.pow_le_mono_r; lia).
  change (2 ^ 15) with 32768 in HW15.
  assert (HW0 : 0 <= W) by (apply Z.pow_nonneg; lia).
  assert (HWr : 0 <= W <= (rt_bud - 1)) by lia.
  pose proof (rt_iwb_iwb_ok J1Zlib w iwb Hwin Hiwb) as Hok.
  pose proof (rt_stW_fields iwb Hok) as (Fm & Fh & Fb & Fwr & Fwb & Fl & Ft & Fwh & Fws & Fsn & Fo).
  (* the prefix *)
  set (F := firstn n enc).
  set (REST' := firstn (n - 2) REST).
  assert (HFr' : F = [b0; b1] ++ REST') by (unfold F, REST'; rewrite HFr; apply firstn_hdr; exact Hn2).
  assert (HSk : skipn 2 enc = REST) by (rewrite HFr; reflexivity).
  rewrite HSk in Hbits. fold REST' in Hbits.
  (* bytes *)
  pose proof HBody as (HBy & (remx & HDX & _) & _).
  assert (HBenc : Forall (fun b => 0 <= b < 256) enc).
  { rewrite HFr. unfold REST. apply Forall_app. split; [constructor; [exact Hb0 | constructor; [exact Hb1 | constructor]]|].
    apply Forall_app. split; [exact HBy|].
    unfold be32. repeat constructor; apply RtTopZ.u8_byte. }
  assert (HBF : Forall (fun b => 0 <= b < 256) F).
  { unfold F. pose proof HBenc as HB2. rewrite <- (firstn_skipn n enc) in HB2.
    apply Forall_app in HB2 as [HB3 _]. exact HB3. }
  assert (HFlen : zlen F <= (rt_bud - 6)).
  { unfold F, zlen. rewrite length_firstn. unfold ZIface.zlength in Henc. lia. }
  assert (Hroom' : 0 <= room <= (rt_bud - 1)) by (pose proof (ZIface.zlength_nonneg Xk); lia).
  (* the window cases, as RtTopZ *)
  assert (HWW : (h_wrap (s_hdr (I3Top.rt_stW iwb)) = 5 \/ h_wrap (s_hdr (I3Top.rt_stW iwb)) = 7)
                /\ (w_wbits (s_win (I3Top.rt_stW iwb)) = 0
                    \/ Z.shiftr b0 4 + 8 <= w_wbits (s_win (I3Top.rt_stW iwb)) <= 15)).
  { rewrite Fwr, Fwb.
    assert (Hu : u8 b0 = b0) by (unfold u8; apply Z.mod_small; lia). rewrite Hu in Hcinfo.
    unfold RtGlueIface.rt_iwb_ok in Hiwb.
    destruct Hiwb as [E|[E|[E|E]]].
    - destruct (iw_class iwb 0 ltac:(lia) ltac:(lia)) as [A B']. rewrite A, B'. split; [left; lia | left; lia].
    - destruct (iw_class iwb 0 ltac:(lia) ltac:(lia)) as [A B']. rewrite A, B'. split; [left; lia | right; lia].
    - destruct (iw_class iwb 2 ltac:(lia) ltac:(lia)) as [A B']. rewrite A, B'. split; [right; lia | left; lia].
    - destruct (iw_class iwb 2 ltac:(lia) ltac:(lia)) as [A B']. rewrite A, B'. split; [right; lia | right; lia]. }
  destruct HWW as [Hwr Hwb].
  (* the start *)
  set (c := inf_ctx (I3Top.rt_argsW iwb F room)).
  set (q0 := inf_st0 (I3Top.rt_argsW iwb F room)).
  assert (Hq0 : q0 = q0r (I3Top.rt_stW iwb) (I3Top.rt_zW iwb) F room).
  { unfold q0. rewrite (I3Top.rt_q0_eqW iwb F room Hok). reflexivity. }
  assert (Hc : zr_cflush_ok c) by exact (RtTopZ.rt_ctx_ok iwb F room).
  destruct (rt_zl_head c (I3Top.rt_stW iwb) (I3Top.rt_zW iwb) b0 b1 REST' room Fm Fh Fb Hwr Hwb Hb0 Hb1 HOK)
    as (q1 & S1 & M1 & B1 & O1 & I1 & Out1 & R1 & Wr1 & Fl1 & Ck1 & L1 & T1 & Wh1 & Ws1 & Sn1 & Of1).
  rewrite <- HFr' in S1, B1.
  assert (HI1 : inf_iter14 1 c q0 = Some q1) by (apply inf_iter14_one; rewrite Hq0; exact S1).
  assert (EST : br_stream (q_br q1) = B ++ T).
  { rewrite B1, HFr'. transitivity (bytes_bits REST'); [exact (zr_br_stream_at [b0; b1] REST' 0)|].
    exact Hbits. }
  assert (EOS : ob_slice (q_ob q1) 0 (o_put (q_ob q1)) = []) by (rewrite O1; reflexivity).
  assert (Hentry1 : zr_body_entry q1).
  { unfold zr_body_entry.
    refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _)))))))))).
    - rewrite B1. unfold br_wf. cbn [br_bits br_hold br_have br_in].
      refine (conj _ (conj _ (conj _ _))); [lia | change (Z.shiftl 1 0) with 1; lia | unfold zlen; lia |].
      exact (zlist_bytes F HBF).
    - rewrite O1. cbn. lia.
    - rewrite O1. cbn. lia.
    - rewrite Out1, O1. cbn. lia.
    - rewrite Out1. lia.
    - rewrite Wh1, Fwh. reflexivity.
    - rewrite Sn1, Fsn. discriminate.
    - rewrite R1. reflexivity.
    - rewrite L1, Fl. reflexivity.
    - apply zr_haligned_bits0. rewrite B1. reflexivity.
    - rewrite B1. cbn [br_have br_bits]. change (0 / 8) with 0.
      assert (HRl : zlen REST' <= zlen F) by (rewrite HFr'; unfold zlen; rewrite length_app; cbn [length]; lia).
      lia. }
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
  assert (Hwalk : exists k q', inf_iter14 k c q1 = Some q' /\ h_mode (s_hdr (q_st q')) = M_TYPE
                    /\ h_last (s_hdr (q_st q')) = 0 /\ br_wf (q_br q') /\ br_stream (q_br q') = T'
                    /\ ob_slice (q_ob q') 0 (o_put (q_ob q')) = Xk /\ q_ret q' = Z_OK
                    /\ SegW W c q1 k /\ u_offset (s_cur (q_st q')) <= W).
  { destruct m' as [|m0].
    - cbn [dec_nb_strict] in HDS'. injection HDS' as ET0 EX0.
      exists 0%nat, q1. split; [reflexivity|]. split; [exact M1|]. split; [rewrite L1, Fl; reflexivity|].
      split; [exact (proj1 Hentry1)|]. split; [rewrite EST; exact ET0|].
      split; [rewrite EOS; exact EX0|]. split; [exact R1|]. split; [exact (segw_nil W c q1)|].
      rewrite Of1, Fo. exact HW0.
    - assert (HXq : zlen Xk <= q_out q1) by (rewrite Out1; unfold ZIface.zlength in Hroom; unfold zlen; lia).
      destruct (bs_walkPW (S (length (br_stream (q_br q1)))) m0 c q1 Xk T' W Hc (Nat.lt_succ_diag_r _) Hentry1 M1
                  ltac:(rewrite EST, EOS; exact HDS') HXq ltac:(rewrite Of1, Fo; exact HW0)
                  ltac:(rewrite EST, EOS; exact HBK') HWr)
        as (k & q' & HI & Hrem & HS & Hwf' & Hop' & Hol' & Hsum & Hm' & Hl' & Hr' & Hin' & Hout' & Hwr' & Hfl'
            & Hws' & Hwh' & Hsn' & Hha' & Hbud' & Hck' & Htot' & HSeg & HoW').
      exists k, q'. split; [exact HI|]. split; [exact Hm'|]. split; [exact Hl'|]. split; [exact Hwf'|].
      split; [exact Hrem|]. split; [exact HS|]. split; [rewrite Hr'; exact R1|]. split; [exact HSeg | exact HoW']. }
  destruct Hwalk as (k & q' & HI & Hm' & Hl' & Hwf' & Hs' & Hx' & Hr' & HSeg & Ho').
  (* the run up to the stall *)
  assert (HIall : inf_iter14 (1 + k) c q0 = Some q') by (rewrite (inf_iter14_add 1 k c q0 q1 HI1); exact HI).
  assert (G0 : GoodW W c q0).
  { apply goodw_plain; rewrite Hq0; cbn [q0r q_st]; [rewrite Fo; exact HW0| | | | |]; rewrite Fm; discriminate. }
  assert (HD : RtDistW2 W c q0).
  { apply (rt_stall_dist W c q0 (1 + k) q' j' Hc (segw_app W c q0 1 q1 k (segw_one W c q0 G0) HI1 HSeg) HIall
             Hm' Hl' Hwf' ltac:(rewrite Hs'; exact ET') Hj' Ho'). }
  exists (1 + k)%nat, q', j'. split; [exact HIall|]. split; [exact Hm'|]. split; [exact Hl'|].
  split; [exact Hwf'|]. split; [rewrite Hs'; exact ET'|]. split; [exact Hj'|]. split; [exact Hx'|].
  split; [exact Hr' | exact HD].
Qed.

End RtBudS.
