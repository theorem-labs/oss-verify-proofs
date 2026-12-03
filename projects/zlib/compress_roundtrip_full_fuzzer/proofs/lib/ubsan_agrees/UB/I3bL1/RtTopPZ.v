(* U twin of                 (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(** * I3bL1.RtTopPZ — piece (b3) of IH3 (iii), part 5: RT's one call on a flush-point prefix of a zlib stream
    (pc-inflate,           ;       ). As I3bL1/RtTopZ.rt_top_zl (              ) for the first n bytes: the header
    (RtHeadZ.rt_zl_head), the m blocks before the flush point (BsPreW.bs_walkPW over Z2FpS.fp_strict), then the
    stall inside the mark prefix T (RtStall3.stall_from_type; a whole mark is walked as one more block), then the
    call close at a Z_OK leave (RtRunOK.rt_run_close_ok): the call answers Z_OK or Z_BUF_ERROR, takes all n bytes
    and gives the first t bytes of X. *)

From Stdlib Require Import ZArith List Lia Bool.
Import ListNotations.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Spec.PngModel Require Import
  Base.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Spec.PngModel Require Import
  Checksum.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Spec.PngModel Require Import
  Chunk.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Spec.PngModel Require Import
  Bits.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Spec.PngModel Require Import
  BwStream.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Spec.PngModel Require Import
  ZBitsIn.
Require Import
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.UB.Spec.PngModel.InflateFast.
Require Import
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.UB.Spec.PngModel.Inflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Spec.PngModel Require Import
  DeflateSpec.
Require Import
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.UB.DeclIface.
Require Import
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.UB.ZRepro.
Require Import
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.UB.ZReproL0E.
Require Import
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.UB.ZReproL0C.
Require Import
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.UB.ZReproQ6I.
Require Import
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.UB.Q6AsmSupport.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees Require Import
  GtAdlerChunk.
Require Import
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.UB.GtInfTotal.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees Require Import
  Gap7Strict.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees Require Decapp.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.UB.ZReproQ6A.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.UB.ZReproQ6W.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.UB.ZL2.J1Frame.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.UB.ZL2.J1FrameE2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.UB.ZL2.Z2FpS.   (*          UB twin *)
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.UB.ZL2.RtGlueIface.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.UB.ZL2.I3Init.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.UB.ZL2.I3Top.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.UB.ZL2.Z2IH4b.   (*          UB twin *)
Require Import
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.UB.I3bL1.RtEntry.
Require Import
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.UB.I3bL1.Seg.
Require Import
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.UB.I3bL1.BsPreW.
Require Import
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.UB.I3bL1.RtHeadZ.
Require Import
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.UB.I3bL1.RtTail.
Require Import
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.UB.I3bL1.RtRun.
Require Import
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.UB.I3bL1.RtInit.
Require Import
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.UB.I3bL1.J1Strict.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.I3bL1 Require Import
  DecBytes.
Require Import
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.UB.I3bL1.RtRunOK.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.UB.I3bL1.RtStall3.   (*          UB twin *)
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.UB.I3bL1.RtTopZ.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.UB.Q6AsmSupport14.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.UB.Spec.PngModel.Inflate14.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.UB.Spec.PngModel.Inflate14Iter.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.UB.ZRepro14.                                    

Import SymbolIdDeclIface.
Local Open Scope Z_scope.

Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Lemma nb_strict_snoc : forall m bits acc T acc' acc'' rem,
  dec_nb_strict m bits acc = Some (T, acc') -> dec_blk_strict T acc' = Some (false, acc'', rem) ->
  dec_nb_strict (S m) bits acc = Some (rem, acc'').
Proof.
  induction m as [|m IH]; intros bits acc T acc' acc'' rem H1 H2; cbn [dec_nb_strict] in H1 |- *.
  - injection H1 as <- <-. rewrite H2. reflexivity.
  - destruct (dec_blk_strict bits acc) as [[[fin a1] r1]|]; [| discriminate H1].
    destruct fin; [discriminate H1|]. exact (IH r1 a1 T acc' acc'' rem H1 H2).
Qed.

Lemma nb_ok_snoc : forall m W bits acc T acc' acc'' rem, dec_nb_strict m bits acc = Some (T, acc') ->
  blocks_ok_nb m W bits acc = true -> dec_blk T acc' = Some (false, acc'', rem) -> blk_ok_b W T = true ->
  blocks_ok_nb (S m) W bits acc = true.
Proof.
  induction m as [|m IH]; intros W bits acc T acc' acc'' rem H1 HB H2 H3; cbn [dec_nb_strict blocks_ok_nb] in *.
  - injection H1 as <- <-. rewrite H2, H3. reflexivity.
  - destruct (dec_blk_strict bits acc) as [[[fin a1] r1]|] eqn:S1; [| discriminate H1].
    destruct fin; [discriminate H1|].
    rewrite (dec_blk_strict_weaken _ _ _ _ _ S1) in HB |- *. apply andb_prop in HB as [HB1 HB2].
    rewrite HB1. exact (IH W r1 a1 T acc' acc'' rem H1 HB2 H2 H3).
Qed.

Lemma mark_strict : forall acc, dec_blk_strict mark acc = Some (false, acc, []).
Proof. intros acc. vm_compute. reflexivity. Qed.

Lemma mark_ok : forall W, blk_ok_b W mark = true.
Proof. intros W. pose proof (Z2IH4b.static_ok_app W false []) as H. rewrite app_nil_r in H. exact H. Qed.

Lemma firstn_hdr : forall (b0 b1 : Z) rest n, (2 <= n)%nat ->
  firstn n ([b0; b1] ++ rest) = [b0; b1] ++ firstn (n - 2) rest.
Proof. intros b0 b1 rest [|[|n]] H; [lia | lia |]. cbn. rewrite Nat.sub_0_r. reflexivity. Qed.

Theorem rt_flush_zl : forall w enc X iwb n B T m j Xk,
  J1Frame J1Zlib w enc X -> RtGlueIface.rt_iwb_ok J1Zlib w iwb -> ZIface.zlength enc <= (rt_bud - 6) ->
  (2 <= n)%nat ->
  bytes_bits (firstn (n - 2) (skipn 2 enc)) = B ++ T -> dec_nb m (B ++ T) [] = Some (T, Xk) ->
  (j <= 10)%nat -> T = firstn j mark ->
  forall room, ZIface.zlength Xk <= room < 2 ^ 64 ->
  exists s' z' rc, ZRepro14.zr_inf_call14 0 (I3Top.rt_stW iwb) (I3Top.rt_zW iwb) (firstn n enc) room
                   = Some (rc, ZIface.zlength (firstn n enc), s', z', Xk)
    /\ (rc = Z_OK \/ rc = Z_BUF_ERROR).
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
                    /\ ob_slice (q_ob q') 0 (o_put (q_ob q')) = Xk /\ q_ret q' = Z_OK).
  { destruct m' as [|m0].
    - cbn [dec_nb_strict] in HDS'. injection HDS' as ET0 EX0.
      exists 0%nat, q1. split; [reflexivity|]. split; [exact M1|]. split; [rewrite L1, Fl; reflexivity|].
      split; [exact (proj1 Hentry1)|]. split; [rewrite EST; exact ET0|].
      split; [rewrite EOS; exact EX0 | exact R1].
    - assert (HXq : zlen Xk <= q_out q1) by (rewrite Out1; unfold ZIface.zlength in Hroom; unfold zlen; lia).
      destruct (bs_walkPW (S (length (br_stream (q_br q1)))) m0 c q1 Xk T' W Hc (Nat.lt_succ_diag_r _) Hentry1 M1
                  ltac:(rewrite EST, EOS; exact HDS') HXq ltac:(rewrite Of1, Fo; exact HW0)
                  ltac:(rewrite EST, EOS; exact HBK') HWr)
        as (k & q' & HI & Hrem & HS & Hwf' & Hop' & Hol' & Hsum & Hm' & Hl' & Hr' & _).
      exists k, q'. split; [exact HI|]. split; [exact Hm'|]. split; [exact Hl'|]. split; [exact Hwf'|].
      split; [exact Hrem|]. split; [exact HS | rewrite Hr'; exact R1]. }
  destruct Hwalk as (k & q' & HI & Hm' & Hl' & Hwf' & Hs' & Hx' & Hr').
  (* the stall *)
  destruct (stall_from_type c q' j' Hc Hm' Hl' Hwf' ltac:(rewrite Hs'; exact ET') Hj')
    as (K & qL & HL & HrL & HoL & HvL).
  assert (HIall : inf_iter14 (1 + k) c q0 = Some q') by (rewrite (inf_iter14_add 1 k c q0 q1 HI1); exact HI).
  pose proof (zr_iterloop_compose14 (1 + k) c q0 q' K _ HIall HL) as HC.
  exact (rt_run_close_ok iwb F room (1 + k + K) qL Xk Hok HBF HFlen Hroom' HC
           ltac:(rewrite HrL; exact Hr') HvL ltac:(rewrite HoL; exact Hx')).
Qed.

End RtBudS.
