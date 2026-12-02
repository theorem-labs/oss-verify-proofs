(* U twin of               (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(*                           (round B of the 1.4 top, P3 split,           s1 /               ): rt14 REPLACE over
          's twp3b text; the proof walks zlib 1.4 (ZRepro14.zr_inf_call14, inf_step14 / inf_iter14 / inf_LEN14 and their
   twins ZReproQ6I14, Inflate14Iter, Q6AsmSupport14, RtStall2.len_starve14; RefW's bits < 8).  Edits marked [14]. *)
(** * ZL2.I3TopSZ — piece (b4) of IH3 (iii), part 6d: the one call at the reference machine on a flush-point
    prefix of a zlib stream (pc-inflate,           ;       ). RT's run up to the stall (I3bL1/RtTopPZr), its
    starving last trips (I3bL1/RtStall, RtStall2, RtStall3), S5 in lockstep (ZL2/I3TopS), the call result at a
    Z_OK leave (ZL2/I3TopS2.zi_step_ok). The call takes all n bytes, gives the first t bytes of X and answers Z_OK
    or Z_BUF_ERROR, at every room from t below 2^31. *)

From Stdlib Require Import ZArith List Lia Bool.
Import ListNotations.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZlibSpec.zmodel Require Import Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZlibSpec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZlibSpec.zmodel Require Import InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZlibSpec.zmodel Require Import Inflate.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.UB.ZlibSpec.zmodel.InflateU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZlibSpec.zmodel Require Import InflateArms.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZlibSpec.zmodel Require Import HarnessFacts.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.UB.ZlibSpec.zmodel.HarnessFactsU.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.UB.ZlibSpec.zmodel.InflateInvC.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.UB.ZlibSpec.zmodel.InflateInvLoop.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Spec.PngModel Require Base.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Spec.PngModel Require Chunk.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Spec.PngModel Require ZBitsIn.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.UB.Spec.PngModel.Inflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.BridgeM Require Import IRelArr.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.UB.BridgeM.IRelInfl.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.UB.BridgeM.IFuelInfl.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.BridgeM Require Import S5IFields.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.UB.BridgeM.IRelInfl14.   (* [14] *)
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.UB.BridgeW.Infl.IInv.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.UB.BridgeW.Infl.IBits.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.UB.BridgeW.Infl.IStep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.GzI Require Import IRealS.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.UB.GzI.IRealSU.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.UB.R2.ZRun.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.UB.R2.ZS2a.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.UB.R2.ZS2f.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.UB.R2.ZS2iH.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.UB.R2.ZS2m.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.UB.R2.ZTrack.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.UB.ZL2.I3Init.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.UB.ZL2.I3Top.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.UB.ZL2.I3TopS.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.UB.ZL2.I3TopS2.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.UB.ZL2.J1Frame.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.UB.ZL2.J1FrameE2.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.UB.ZL2.RtGlueIface.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.UB.ZL2.RtGlueJ1.   (*          UB twin *)
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.UB.ZReproL0E.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.UB.ZReproQ6I.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees Require DeflateSpec.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.UB.ZReproQ6I14.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.UB.Q6AsmSupport14.   (* [14] *)
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.UB.Spec.PngModel.Inflate14Iter.   (* [14] *)
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.UB.I3bL1.RtStall.   (*          UB twin *)
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.UB.I3bL1.RtStall2.   (*          UB twin *)
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.UB.I3bL1.RtStall3.   (*          UB twin *)
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.UB.I3bL1.RtTopZ.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.UB.I3bL1.RtTopPZr.
Local Open Scope Z_scope.

(** The leave of S5's loop from the fresh handle: next + have is the input's length (pinv along the loop). *)
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Lemma leave_next_len : forall iwb F room wl, iwb_ok iwb ->
  Forall (fun b => 0 <= b < 256) F -> zlength F < rt_bud -> 0 <= room < 2 ^ 64 ->
  inf_loop ivar_ref Z_NO_FLUSH (w0W iwb F room) = (SLeave, wl) -> ir_next (w_r wl) + ir_have (w_r wl) = zlength F.
Proof.
  intros iwb F room wl Hz Hb Hlen Hn Ew.
  pose proof (pinv_w0W iwb F room Hz Hb Hlen ltac:(lia)) as PI. pose proof PI as ((HNI & HNO) & _).   (*          room < 2^31 gives the U form's room < 2^64 *)
  destruct (ZS2a.loop_answers ivar_ref Z_NO_FLUSH _ _ _ _ HNI HNO (w0W iwb F room) PI) as (m & ym & SN & Hall & Hend).
  destruct Hend as [(yf & Ed & El) | (rc & yf & Ed & El)]; rewrite Ew in El; [| discriminate El].
  injection El as <-.
  pose proof (Hall ym (ZTrack.StepsN_Steps _ _ _ _ _ SN)) as Pym.
  destruct (InflateInvLoop.dispatch_ok ivar_ref Z_NO_FLUSH _ _ _ _ HNI HNO ym Pym) as (_ & AP). rewrite Ed in AP.
  destruct AP as (LRf & _).
  destruct (ZS2iH.LR_regs _ _ _ _ _ LRf) as (_ & _ & E & _). rewrite E. reflexivity.
Qed.

(** S5's output below put is RT's, under iw_rel. *)
Lemma rel_out : forall w q, iw_rel w q ->
  arr_slice (ic_outbuf (w_c w)) 0 (ir_put (w_r w)) = RI.ob_slice (RI.q_ob q) 0 (RI.o_put (RI.q_ob q)).
Proof.
  intros w q H.
  destruct H as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Hput & _ & Hp0 & _ & _ & Harr & _).
  rewrite (arr_rel_slice _ _ 0 (ir_put (w_r w)) 0 (ir_put (w_r w)) Harr) by lia.
  unfold RI.ob_slice. rewrite Hput. reflexivity.
Qed.

Lemma rel_ret : forall w q, iw_rel w q -> ir_ret (w_r w) = RI.q_ret q.
Proof. intros w q H. destruct H as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hr). exact Hr. Qed.

Theorem zi_flush_zl : forall w enc X iwb n B T m j Xk,
  J1Frame.J1Frame J1Frame.J1Zlib w enc X -> RtGlueIface.rt_iwb_ok J1Frame.J1Zlib w iwb ->
  zlength enc <= (rt_bud - 6) -> (2 <= n)%nat ->
  Bits.bytes_bits (firstn (n - 2) (skipn 2 enc)) = B ++ T ->
  J1FrameE2.dec_nb m (B ++ T) [] = Some (T, Xk) -> (j <= 10)%nat -> T = firstn j J1FrameE2.mark ->
  iwb_zga iwb -> hdr_ok iwb (firstn n enc) ->
  forall room, zlength Xk <= room < 2 ^ 64 ->
  forall (ptr : Type) (p : ptr) a, exists i1 msg rc,
    zi_step (iW [] p iwb) (firstn n enc) room (Some a) = (i1, zlength (firstn n enc), Xk, rc, msg)
    /\ (rc = Z_OK \/ rc = Z_BUF_ERROR).
Proof.
  intros w enc X iwb n B T m j Xk HJ Hiwb Henc Hn2 Hbits Hnb Hj ET Hz Hgz room Hroom ptr p a.
  set (F := firstn n enc) in *.
  pose proof (RtGlueJ1.j1_frame_bytes _ w enc X HJ) as HbE.
  assert (Hb : Forall (fun b => 0 <= b < 256) F).
  { unfold F. pose proof HbE as HB2. rewrite <- (firstn_skipn n enc) in HB2.
    apply Forall_app in HB2 as [HB3 _]. exact HB3. }
  assert (HFl : zlength F <= zlength enc) by (unfold F, zlength; rewrite length_firstn; lia).
  assert (Hlen : zlength F < rt_bud) by lia.
  assert (HF4 : zlength F + 4 < rt_bud) by lia.
  assert (Hrm : 0 <= room < 2 ^ 64) by (pose proof (zlength_nonneg Xk); lia).
  destruct (RtTopPZr.rt_flush_zl_run w enc X iwb n B T m j Xk HJ Hiwb Henc Hn2 Hbits Hnb Hj ET room Hroom)
    as (k & q' & j' & HI & Hm & Hl & Hwf & Hs & Hj' & Hx & Hr & _).
  fold F in HI.
  set (c := RI.inf_ctx (rt_argsW iwb F room)) in *.
  assert (Hc : ZReproL0E.zr_cflush_ok c) by exact (RtTopZ.rt_ctx_ok iwb F room).
  assert (Hok : izc_ok F room = true).
  { unfold izc_ok. apply andb_true_intro. split; [apply andb_true_intro; split|].
    - apply Z.ltb_lt. unfold zlength in HF4. exact HF4.
    - apply Z.leb_le. lia.
    - apply Z.ltb_lt. lia. }
  (* the S5 leave, and the facts the call result reads *)
  assert (HW : exists wl, inf_loop ivar_ref Z_NO_FLUSH (w0W iwb F room) = (SLeave, wl)
                 /\ ir_have (w_r wl) = 0 /\ ir_ret (w_r wl) = Z_OK /\ is_mode (w_s wl) <> MEM
                 /\ arr_slice (ic_outbuf (w_c wl)) 0 (ir_put (w_r wl)) = Xk).
  { destruct (Nat.lt_ge_cases j' 3) as [J3 | J3].
    - (* TYPEDO starves *)
      assert (HL : Z.of_nat (length (ZReproQ6A.br_stream (RI.q_br q'))) < 3).
      { rewrite Hs, length_firstn. cbn [length J1FrameE2.mark]. lia. }
      destruct (RtStall.nb_starve 3 (RI.q_br q') Hwf ltac:(lia) HL) as (b' & Enb & Wb' & Vb' & Sb').
      destruct (s5_flush_type iwb F room k q' b' Hz Hb Hlen Hrm Hgz HI Hm Hl Enb Vb') as (w' & EL & Hbr & Hiw).
      exists (wbr w' b'). split; [exact EL|].
      pose proof Hbr as (_ & _ & _ & Hhv & _). split; [rewrite Hhv; exact Vb'|].
      pose proof (proj1 (proj1 Hiw)) as Hrel.
      split; [change (ir_ret (w_r w') = Z_OK); rewrite (rel_ret w' q' Hrel), Hr; reflexivity|].
      split; [change (is_mode (w_s w') <> MEM); rewrite (inv_mode w' q' Hiw); unfold RI.q_mode; rewrite Hm;
              discriminate|].
      change (arr_slice (ic_outbuf (w_c w')) 0 (ir_put (w_r w')) = Xk). rewrite (rel_out w' q' Hrel). exact Hx.
    - (* the fixed arm, then LEN starves *)
      assert (HF : RI.n_flush c <> RI.Z_TREES) by (destruct Hc as [_ HT]; exact HT).
      rewrite (RtStall3.mark_split j' ltac:(lia)) in Hs.
      destruct (RtStall2.typedo_mark c q' (j' - 3) HF Hl Hwf Hs) as (q2 & E2 & W2 & S2 & M2 & L2 & TL2 & TB2 & Fr2).
      destruct Fr2 as (Fob & _ & _ & Fret & _).
      assert (Es : RI14.inf_step14 c q' = RI.InfCont q2) by (rewrite (ZReproQ6I14.zr_step_at_type14 c q' Hc Hm); exact E2).
      assert (Hz2 : ZReproQ6A.br_stream (RI.q_br q2) = repeat false (length (ZReproQ6A.br_stream (RI.q_br q2))))
        by (rewrite S2, repeat_length; reflexivity).
      assert (Ht0 : RBa.c_bits (RI.tbl_of (RI.q_st q2) RI.TRlenfix 0) = 7) by exact RtStall2.lenfix0_bits.
      assert (HL2 : Z.of_nat (length (ZReproQ6A.br_stream (RI.q_br q2))) < RBa.c_bits (RI.tbl_of (RI.q_st q2) RI.TRlenfix 0)).
      { rewrite Ht0, S2, repeat_length. apply (Nat2Z.inj_lt _ 7). lia. }
      assert (HL3 : RBa.c_bits (RI.tbl_of (RI.q_st q2) RI.TRlenfix 0) <= 32) by (rewrite Ht0; lia).
      destruct (RtStall.fetch_starve0 (RI.tbl_of (RI.q_st q2) RI.TRlenfix) 9 (RI.q_br q2) W2 ltac:(lia) Hz2 HL2 HL3)
        as (b' & Ef & Wb' & Vb' & Sb').
      assert (Hv6 : RB.br_have (RI.q_br q2) < 6).
      { pose proof (ZReproQ6A.br_stream_length (RI.q_br q2) W2) as BL. pose proof W2 as (Hb2 & _ & Hv & _).
        rewrite S2, repeat_length in BL.
        assert (Bj : Z.of_nat (j' - 3) <= 6) by (apply (Nat2Z.inj_le _ 6); lia). lia. }
      rewrite <- TL2, <- TB2 in Ef.
      destruct (s5_flush_len iwb F room k q' q2 b' Hz Hb Hlen Hrm Hgz HI Hm Es M2 Hv6 Ef Vb')
        as (w2 & wl & EL & Hbr & Ec & Ep & Er & Hi2 & Hml).
      exists wl. split; [exact EL|].
      pose proof Hbr as (_ & _ & _ & Hhv & _). split; [rewrite Hhv; exact Vb'|].
      pose proof (proj1 (proj1 Hi2)) as Hrel.
      split; [rewrite Er, (rel_ret w2 q2 Hrel), Fret, Hr; reflexivity|].
      split; [rewrite Hml; discriminate|].
      rewrite Ec, Ep, (rel_out w2 q2 Hrel), Fob. exact Hx. }
  destruct HW as (wl & EL & Hv & Hret & Hmem & Hxs).
  pose proof (leave_next_len iwb F room wl (iwb_zga_ok iwb Hz) Hb Hlen Hrm EL) as Hnl.
  assert (Hnext : ir_next (w_r wl) = zlength F) by lia.
  pose proof (s0W_facts iwb) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hchk & _).
  assert (Ep : forall ans, inflate_p ivar_ref ans (ii_x (iW [] p iwb)) (izc (iW [] p iwb) F room) Z_NO_FLUSH
                           = inf_leave_p ans Z_NO_FLUSH wl).
  { intros ans. rewrite (izc_iW ptr p iwb F room Hb), iWx.
    rewrite (ZS2f.inflate_p_unf ivar_ref ans (s0W iwb) (mkZCall F room (z0W iwb)) Z_NO_FLUSH Hchk).
    rewrite (ZS2m.cs_W1M (s0W iwb) (mkZCall F room (z0W iwb))).
    change (InflateInvApi.W1M (s0W iwb) (icall_of_zcall (mkZCall F room (z0W iwb)))) with (w0W iwb F room).
    rewrite EL. reflexivity. }
  exact (zi_step_ok ptr (iW [] p iwb) F room Xk wl (iWw ptr p iwb) Hok Ep Hret Hmem Hnext Hxs a).
Qed.

End RtBudS.
