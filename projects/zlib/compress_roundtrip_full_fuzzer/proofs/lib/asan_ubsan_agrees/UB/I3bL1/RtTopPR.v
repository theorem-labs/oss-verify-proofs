(* U twin of                 (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(** * I3bL1.RtTopPR — piece (b) of IH3 (iii): RT's run on a flush-point prefix of a raw stream, up to the stall
    (pc-inflate,           ;       ). At wrap 0 RT's HEAD falls into TYPEDO in the same step (ZL2/I3Raw), so the run
    is read from [qT], the start with its mode set to TYPEDO: RT's steps from the start and from [qT] are the same
    ([iter_q0_qT]). Before the first block the stall is at [qT] itself (TYPEDO); after m blocks it is at TYPE
    (BsPreW.bs_blocksPW from HEAD, as I3bL1/RtTopR). Link 1's RtDistW2 at 2 ^ j1_weff w from [qT]
    (RtStallTD.rt_stall_dist_td). *)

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
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.W2Stream.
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees Require Import UB.Spec.PngModel.Inflate14.                                    

Require Import
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.I3bL1.RtRunOK.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.I3bL1.RtStall3.   (*          UB twin *)
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.I3bL1.RtTopZ.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.I3bL1.RtTopPZ.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.I3bL1.RtFlushD.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.I3bL1.RtStallTD.
Import SymbolIdDeclIface.
Local Open Scope Z_scope.

Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

(** [14]               ZReproQ6I.zr_step_at_head0 at 1.4 (the plain RtTopR's zr_step14_at_head0, local here): at
    wrap 0, 1.4's HEAD goes straight to TYPEDO as 1.3.1's does. *)
Lemma zr_step14_at_head0PR : forall c q,
  h_mode (s_hdr (q_st q)) = M_HEAD -> h_wrap (s_hdr (q_st q)) = 0 ->
  inf_step14 c q = inf_TYPEDO c (qmode q M_TYPEDO).
Proof.
  intros c q Hm Hw. unfold inf_step14, q_mode. rewrite Hm.
  unfold inf_HEAD14. cbv zeta. rewrite Hw. reflexivity.
Qed.

Theorem rt_flush_raw_run : forall w enc X iwb n B T m j Xk,
  J1Frame J1Raw w enc X -> RtGlueIface.rt_iwb_ok J1Raw w iwb -> ZIface.zlength enc <= (rt_bud - 6) ->
  bytes_bits (firstn n enc) = B ++ T -> dec_nb m (B ++ T) [] = Some (T, Xk) ->
  (j <= 10)%nat -> T = firstn j mark ->
  forall room, ZIface.zlength Xk <= room < 2 ^ 64 ->
  exists k q' j', inf_iter14 k (inf_ctx (I3Top.rt_argsW iwb (firstn n enc) room))
                      (qmode (inf_st0 (I3Top.rt_argsW iwb (firstn n enc) room)) M_TYPEDO) = Some q'
    /\ (h_mode (s_hdr (q_st q')) = M_TYPE \/ h_mode (s_hdr (q_st q')) = M_TYPEDO)
    /\ h_last (s_hdr (q_st q')) = 0 /\ br_wf (q_br q')
    /\ br_stream (q_br q') = firstn j' mark /\ (j' <= 9)%nat
    /\ ob_slice (q_ob q') 0 (o_put (q_ob q')) = Xk /\ q_ret q' = Z_OK
    /\ RtDistW2 (2 ^ j1_weff w) (inf_ctx (I3Top.rt_argsW iwb (firstn n enc) room))
         (qmode (inf_st0 (I3Top.rt_argsW iwb (firstn n enc) room)) M_TYPEDO).
Proof.
  intros w enc X iwb n B T m j Xk HJ Hiwb Henc Hbits Hnb Hj ET room Hroom.
  assert (HT10 : (length T <= 10)%nat) by (rewrite ET, length_firstn; cbn [length mark]; lia).
  assert (Hbits0 : bytes_bits (firstn (n - j1_hlen J1Raw) (skipn (j1_hlen J1Raw) enc)) = B ++ T)
    by (cbn [j1_hlen skipn]; rewrite Nat.sub_0_r; exact Hbits).
  destruct (fp_strict J1Raw w enc X n Xk B T m HJ (Nat.le_0_l n) Hbits0 Hnb HT10) as (HDS & HBK).
  destruct HJ as (Hwin & HBody).
  set (W := 2 ^ j1_weff w).
  pose proof (j1_weff_range J1Raw w Hwin) as [Hweff Hw8].
  assert (HW15 : W <= 2 ^ 15) by (apply Z.pow_le_mono_r; lia).
  change (2 ^ 15) with 32768 in HW15.
  assert (HW0 : 0 <= W) by (apply Z.pow_nonneg; lia).
  assert (HWr : 0 <= W <= (rt_bud - 1)) by lia.
  pose proof (rt_iwb_iwb_ok J1Raw w iwb Hwin Hiwb) as Hok.
  pose proof (rt_stW_fields iwb Hok) as (Fm & Fh & Fb & Fwr & Fwb & Fl & Ft & Fwh & Fws & Fsn & Fo).
  assert (Hw0 : h_wrap (s_hdr (I3Top.rt_stW iwb)) = 0).
  { rewrite Fwr. unfold RtGlueIface.rt_iwb_ok in Hiwb. cbv iota in Hiwb. exact (proj1 (iw_raw iwb ltac:(lia))). }
  set (F := firstn n enc) in *.
  (* bytes and lengths *)
  pose proof HBody as (HBy & _ & _).
  assert (HBF : Forall (fun b => 0 <= b < 256) F).
  { unfold F. pose proof HBy as HB2. rewrite <- (firstn_skipn n enc) in HB2.
    apply Forall_app in HB2 as [HB3 _]. exact HB3. }
  assert (HFlen : zlen F <= (rt_bud - 6)).
  { unfold F, zlen. rewrite length_firstn. unfold ZIface.zlength in Henc. lia. }
  assert (HXn : zlen Xk <= room) by exact (proj1 Hroom).
  assert (Hroom' : 0 <= room <= (rt_bud - 1)) by (pose proof (ZIface.zlength_nonneg Xk); lia).
  assert (HE0 : 0 <= zlen F) by (unfold zlen; lia).
  (* the start *)
  set (c := inf_ctx (I3Top.rt_argsW iwb F room)).
  set (q0 := inf_st0 (I3Top.rt_argsW iwb F room)).
  assert (Hq0 : q0 = q0r (I3Top.rt_stW iwb) (I3Top.rt_zW iwb) F room).
  { unfold q0. rewrite (I3Top.rt_q0_eqW iwb F room Hok). reflexivity. }
  assert (Hc : zr_cflush_ok c) by exact (RtTopZ.rt_ctx_ok iwb F room).
  assert (Hm0 : h_mode (s_hdr (q_st q0)) = M_HEAD) by (rewrite Hq0; exact Fm).
  assert (Hwr0 : h_wrap (s_hdr (q_st q0)) = 0) by (rewrite Hq0; exact Hw0).
  assert (EB0 : q_br q0 = {| br_in := zlist F; br_have := zlen F; br_next := 0; br_hold := 0; br_bits := 0 |})
    by (rewrite Hq0; reflexivity).
  assert (EO0 : q_ob q0 = {| o_buf := zzero; o_put := 0; o_left := room |}) by (rewrite Hq0; reflexivity).
  assert (EST : br_stream (q_br q0) = B ++ T).
  { rewrite EB0. transitivity (bytes_bits F); [exact (zr_br_stream_at [] F 0) | exact Hbits]. }
  assert (EOS : ob_slice (q_ob q0) 0 (o_put (q_ob q0)) = []) by (rewrite EO0; reflexivity).
  assert (Hwf0 : br_wf (q_br q0)).
  { rewrite EB0. unfold br_wf. cbn [br_bits br_hold br_have br_in].
    refine (conj _ (conj _ (conj _ _))); [lia | change (Z.shiftl 1 0) with 1; lia | lia |].
    exact (zlist_bytes F HBF). }
  assert (G0 : GoodW W c q0).
  { apply goodw_plain; [rewrite Hq0; cbn [q0r q_st]; rewrite Fo; exact HW0| | | | |]; rewrite Hm0; discriminate. }
  set (qT := qmode q0 M_TYPEDO).
  assert (Est : inf_step14 c q0 = inf_step14 c qT).
  { rewrite (zr_step14_at_head0PR c q0 Hm0 Hwr0), (step_td c qT Hc (or_intror eq_refl)). reflexivity. }
  assert (HoT : u_offset (s_cur (q_st qT)) <= W) by (unfold qT; rewrite Hq0; cbn [q0r qmode qset_st set_mode q_st s_cur]; rewrite Fo; exact HW0).
  assert (GT : GoodW W c qT) by (apply goodw_plain; [exact HoT | | | | |]; discriminate).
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
  assert (Hwalk : exists k q', inf_iter14 k c qT = Some q'
                    /\ (h_mode (s_hdr (q_st q')) = M_TYPE \/ h_mode (s_hdr (q_st q')) = M_TYPEDO)
                    /\ h_last (s_hdr (q_st q')) = 0 /\ br_wf (q_br q') /\ br_stream (q_br q') = T'
                    /\ ob_slice (q_ob q') 0 (o_put (q_ob q')) = Xk /\ q_ret q' = Z_OK
                    /\ SegW W c qT k /\ u_offset (s_cur (q_st q')) <= W).
  { destruct m' as [|m0].
    - (* the stall before any block: at qT *)
      cbn [dec_nb_strict] in HDS'. injection HDS' as ET0 EX0.
      exists 0%nat, qT. split; [reflexivity|]. split; [right; reflexivity|].
      split; [unfold qT; rewrite Hq0; cbn [q0r q_st qmode qset_st set_mode s_hdr h_last]; exact Fl|].
      split; [exact Hwf0|]. split; [change (q_br qT) with (q_br q0); rewrite EST; exact ET0|].
      split; [change (q_ob qT) with (q_ob q0); rewrite EOS; exact EX0|].
      split; [unfold qT; rewrite Hq0; reflexivity|]. split; [exact (segw_nil W c qT) | exact HoT].
    - (* m0 + 1 blocks from HEAD, then TYPE *)
      assert (PACK : bs_packPW c q0 Xk T' W).
      { apply (bs_blocksPW (length (br_stream (q_br q0))) m0 c q0 qT Xk T' W Hc).
        { intros q0' m1 X0 rem0 Hf He0 Hm0' HD0 HX0' HBK0 HO0.
          exact (bs_walkPW (S (length (br_stream (q_br q0')))) m1 c q0' X0 rem0 W Hc (Nat.lt_succ_diag_r _)
                   He0 Hm0' HD0 HX0' HO0 HBK0 HWr). }
        { exact (Nat.le_refl _). }
        { exact Hwf0. }
        { rewrite EO0. cbn. lia. }
        { rewrite EO0. cbn. lia. }
        { rewrite EO0. rewrite Hq0. cbn [q0r q_out o_put o_left]. lia. }
        { rewrite Hq0. cbn [q0r q_out]. lia. }
        { rewrite Hq0. cbn [q0r q_st]. exact Fwh. }
        { rewrite Hq0. cbn [q0r q_st]. rewrite Fsn. discriminate. }
        { rewrite Hq0. reflexivity. }
        { apply zr_haligned_bits0. rewrite EB0. reflexivity. }
        { rewrite EB0. cbn [br_have br_bits]. change (0 / 8) with 0. lia. }
        { rewrite EOS, EST. exact HDS'. }
        { rewrite Hq0. cbn [q0r q_out]. exact HXn. }
        { exact (zr_step14_at_head0PR c q0 Hm0 Hwr0). }
        { reflexivity. }
        { reflexivity. }
        { reflexivity. }
        { reflexivity. }
        { reflexivity. }
        { unfold qT. rewrite Hq0. cbn [q0r q_st qmode qset_st set_mode s_hdr h_last]. exact Fl. }
        { reflexivity. }
        { reflexivity. }
        { reflexivity. }
        { reflexivity. }
        { reflexivity. }
        { reflexivity. }
        { reflexivity. }
        { reflexivity. }
        { exact G0. }
        { rewrite EOS, EST. exact HBK'. }
        { exact HWr. } }
      destruct PACK
        as (k & q' & HI & Hrem & HS & Hwf' & Hop' & Hol' & Hsum & Hm' & Hl' & Hr' & Hin' & Hout' & Hwr' & Hfl'
            & Hws' & Hwh' & Hsn' & Hha' & Hbud' & Hck' & Htot' & HSeg & HoW').
      destruct k as [|k'].
      { exfalso. cbn [inf_iter14] in HI. injection HI as <-. rewrite Hm0 in Hm'. discriminate Hm'. }
      exists (S k'), q'.
      split; [cbn [inf_iter14] in HI |- *; rewrite <- Est; exact HI|].
      split; [left; exact Hm'|]. split; [exact Hl'|]. split; [exact Hwf'|]. split; [exact Hrem|].
      split; [exact HS|]. split; [rewrite Hr'; rewrite Hq0; reflexivity|].
      split; [|exact HoW'].
      intros j0 x Hj0 Hx. destruct j0 as [|j1].
      + cbn [inf_iter14] in Hx. injection Hx as <-. exact GT.
      + apply (HSeg (S j1) x Hj0). cbn [inf_iter14] in Hx |- *. rewrite Est. exact Hx. }
  destruct Hwalk as (k & q' & HI & Hm' & Hl' & Hwf' & Hs' & Hx' & Hr' & HSeg & Ho').
  assert (HD : RtDistW2 W c qT).
  { apply (rt_stall_dist_td W c qT k q' j' Hc HSeg HI Hm' Hl' Hwf' ltac:(rewrite Hs'; exact ET') Hj' Ho'). }
  exists k, q', j'. split; [exact HI|]. split; [exact Hm'|]. split; [exact Hl'|].
  split; [exact Hwf'|]. split; [rewrite Hs'; exact ET'|]. split; [exact Hj'|]. split; [exact Hx'|].
  split; [exact Hr' | exact HD].
Qed.

End RtBudS.
