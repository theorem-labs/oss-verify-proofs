(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* U twin of                (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(*                           (round B of the 1.4 top, P3 split,           s1 /               ): rt14 REPLACE over
          's twp3b text; the proof walks zlib 1.4 (ZRepro14.zr_inf_call14, inf_step14 / inf_iter14 / inf_LEN14 and their
   twins ZReproQ6I14, Inflate14Iter, Q6AsmSupport14, RtStall2.len_starve14; RefW's bits < 8).  Edits marked [14]. *)
(** * ZL2.I3TopSRb — the second half of ZL2/I3TopSR (split by                     ): the call and the
    distance bound at raw windowBits from RT's run. *)

From Stdlib Require Import ZArith List Lia Bool.
Import ListNotations.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.Inflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.ZlibSpec.zmodel.InflateU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.InflateArms.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.ZlibSpec.zmodel.InflateArmsU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.HarnessFacts.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.ZlibSpec.zmodel.HarnessFactsU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.ZlibSpec.zmodel.InflateInv.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.ZlibSpec.zmodel.InflateInvCall.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.ZlibSpec.zmodel.InflateInvApi.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.InflateInvW.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.ZlibSpec.zmodel.InflateInvC.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.ZlibSpec.zmodel.InflateInvLoop.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Spec.PngModel.Base.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Spec.PngModel.Chunk.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Spec.PngModel.ZBitsIn.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.Spec.PngModel.Inflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.BridgeM.IRelArr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeM.IRelInfl.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeM.IFuelInfl.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.BridgeM.S5IFields.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeM.IRelInfl14.   (* [14] *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeW.Infl.IInv.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeW.Infl.IBits.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeW.Infl.IStep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeW.Infl.ILoopSL.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.GzI.IRealS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.GzI.IRealSU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.R2.ZRun.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.R2.ZS2a.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.R2.ZS2f.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.R2.ZS2iH.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.R2.ZS2m.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.R2.ZTrack.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.R2W.ZWinD.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.ZL2.I3Init.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.ZL2.I3Top.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.ZL2.I3TopS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.ZL2.I3TopS2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.ZL2.J1FrameE2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.ZL2.I4bS2l31.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.ZL2.I3bComp.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require NoAsan.UB.ZL2.I3TopSZ.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.ZL2.I3Raw.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require NoAsan.UB.ZL2.I3TopSR.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.ZL2.I3bFastS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.ZL2.I3bBaseS2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.ZL2.I3bBaseW.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.ZL2.I3bBrAll.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.ZL2.I3bOffS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.ZReproL0E.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.ZReproQ6I.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.ZReproQ6A.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.Q6AsmSupport.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.ZReproQ6I14.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.Q6AsmSupport14.   (* [14] *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.Spec.PngModel.Inflate14Iter.   (* [14] *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.I3bL1.RtEntry.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.I3bL1.RtStall.   (*          UB twin *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require NoAsan.UB.I3bL1.RtStall2.   (*          UB twin *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require NoAsan.UB.I3bL1.RtStall3.   (*          UB twin *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require NoAsan.UB.I3bL1.RtStallTD.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.I3bL1.RtTopZ.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.I3bL1.RtInit.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

(** ** The call and the bound, from RT's run *)

(** A mode update keeps the offset; a rewrite, so that no conversion unfolds the fresh state. *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Lemma iset_mode_off : forall s m, is_offset (iset_mode s m) = is_offset s.
Proof. intros s m. reflexivity. Qed.

(** The call's answer from the zmodel's leave (I3TopSZ.zi_flush_zl's last part, for any windowBits). *)
Theorem call_of_leave : forall iwb F room Xk wl, iwb_ok iwb -> Forall (fun b => 0 <= b < 256) F ->
  zlength F + 4 < rt_bud -> 0 <= room < 2 ^ 64 ->
  inf_loop ivar_ref Z_NO_FLUSH (w0W iwb F room) = (SLeave, wl) -> ir_have (w_r wl) = 0 -> ir_ret (w_r wl) = Z_OK ->
  is_mode (w_s wl) <> MEM -> arr_slice (ic_outbuf (w_c wl)) 0 (ir_put (w_r wl)) = Xk ->
  forall (ptr : Type) (p : ptr) a, exists i1 msg rc,
    zi_step (iW [] p iwb) F room (Some a) = (i1, zlength F, Xk, rc, msg) /\ (rc = Z_OK \/ rc = Z_BUF_ERROR).
Proof.
  intros iwb F room Xk wl Hk Hb HF4 Hrm EL Hv Hret Hmem Hxs ptr p a.
  assert (Hlen : zlength F < rt_bud) by lia.
  assert (Hok : izc_ok F room = true).
  { unfold izc_ok. apply andb_true_intro. split; [apply andb_true_intro; split|].
    - apply Z.ltb_lt. unfold zlength in HF4. exact HF4.
    - apply Z.leb_le. lia.
    - apply Z.ltb_lt. lia. }
  pose proof (I3TopSZ.leave_next_len iwb F room wl Hk Hb Hlen Hrm EL) as Hnl.
  assert (Hnext : ir_next (w_r wl) = zlength F) by lia.
  pose proof (s0W_facts iwb) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hchk & _).
  assert (Ep : forall ans, inflate_p ivar_ref ans (ii_x (iW [] p iwb)) (izc (iW [] p iwb) F room) Z_NO_FLUSH
                           = inf_leave_p ans Z_NO_FLUSH wl).
  { intros ans. rewrite (izc_iW ptr p iwb F room Hb), iWx.
    rewrite (UB.R2W.ZS2f.inflate_p_unf ivar_ref ans (s0W iwb) (mkZCall F room (z0W iwb)) Z_NO_FLUSH Hchk).
    rewrite (UB.R2W.ZS2m.cs_W1M (s0W iwb) (mkZCall F room (z0W iwb))).
    change (InflateInvApi.W1M (s0W iwb) (icall_of_zcall (mkZCall F room (z0W iwb)))) with (w0W iwb F room).
    rewrite EL. reflexivity. }
  exact (zi_step_ok ptr (iW [] p iwb) F room Xk wl (iWw ptr p iwb) Hok Ep Hret Hmem Hnext Hxs a).
Qed.

Lemma raw_stall : forall iwb F room k q' j' Xk,
  iwb_raw iwb ->
  Forall (fun b => 0 <= b < 256) F ->
  zlength F + 4 < rt_bud ->
  zlength Xk <= room < 2 ^ 64 ->
  UB.Spec.PngModel.Inflate14.inf_iter14 k (UB.Spec.PngModel.Inflate.inf_ctx (rt_argsW iwb F room))
    (UB.Spec.PngModel.Inflate.qmode (UB.Spec.PngModel.Inflate.inf_st0 (rt_argsW iwb F room))
    UB.Spec.PngModel.Inflate.M_TYPEDO) = Some q' ->
  UB.Spec.PngModel.Inflate.h_mode (UB.Spec.PngModel.Inflate.s_hdr (UB.Spec.PngModel.Inflate.q_st q')) =
    UB.Spec.PngModel.Inflate.M_TYPE \/ UB.Spec.PngModel.Inflate.h_mode (UB.Spec.PngModel.Inflate.s_hdr
    (UB.Spec.PngModel.Inflate.q_st q')) = UB.Spec.PngModel.Inflate.M_TYPEDO ->
  UB.Spec.PngModel.Inflate.h_last (UB.Spec.PngModel.Inflate.s_hdr (UB.Spec.PngModel.Inflate.q_st q')) = 0 ->
  ZBitsIn.br_wf (UB.Spec.PngModel.Inflate.q_br q') ->
  ZReproQ6A.br_stream (UB.Spec.PngModel.Inflate.q_br q') = firstn j' J1FrameE2.mark ->
  (j' <= 9)%nat ->
  UB.Spec.PngModel.Inflate.ob_slice (UB.Spec.PngModel.Inflate.q_ob q') 0 (UB.Spec.PngModel.Inflate.o_put
    (UB.Spec.PngModel.Inflate.q_ob q')) = Xk ->
  UB.Spec.PngModel.Inflate.q_ret q' = Base.Z_OK ->
  exists K qL wl, UB.Spec.PngModel.Inflate14.inf_loop14 K (UB.Spec.PngModel.Inflate.inf_ctx (rt_argsW iwb F room))
    (UB.Spec.PngModel.Inflate.qmode (UB.Spec.PngModel.Inflate.inf_st0 (rt_argsW iwb F room))
    UB.Spec.PngModel.Inflate.M_TYPEDO) = Some (UB.Spec.PngModel.Inflate.InfLeave qL) /\ UB.Spec.PngModel.Inflate.q_ret
    qL = Base.Z_OK
  /\ LVSb (UB.Spec.PngModel.Inflate.inf_ctx (rt_argsW iwb F room)) (UB.Spec.PngModel.Inflate.qmode
    (UB.Spec.PngModel.Inflate.inf_st0 (rt_argsW iwb F room)) UB.Spec.PngModel.Inflate.M_TYPEDO) /\ inf_loop ivar_ref
    Z_NO_FLUSH (w0W iwb F room) = (SLeave, wl)
  /\ ir_have (w_r wl) = 0 /\ ir_ret (w_r wl) = Z_OK /\ ~ I3bOffS.E4 (w_s wl) /\ is_mode (w_s wl) <> MEM
  /\ arr_slice (ic_outbuf (w_c wl)) 0 (ir_put (w_r wl)) = Xk.
Proof.
  intros iwb F room k q' j' Xk Hr Hb HF4 Hroom HI Hm Hl Hwf Hs Hj' Hx Hr0.
  assert (Hlen : zlength F < rt_bud) by lia. assert (Hrm : 0 <= room < 2 ^ 64) by (pose proof (zlength_nonneg Xk); lia).
    assert (Hk : iwb_ok iwb) by (right; left; exact Hr). set (c := UB.Spec.PngModel.Inflate.inf_ctx (rt_argsW iwb F
    room)) in *. set (qT := UB.Spec.PngModel.Inflate.qmode (UB.Spec.PngModel.Inflate.inf_st0 (rt_argsW iwb F room))
    UB.Spec.PngModel.Inflate.M_TYPEDO) in *.
  assert (Hc : ZReproL0E.zr_cflush_ok c) by exact (RtTopZ.rt_ctx_ok iwb F room).
  pose proof (entry_ctxW iwb F room) as Hcr.
  destruct (RtStallTD.stall_from_td c q' j' Hc Hm Hl Hwf Hs Hj') as (K & qL & HLq & HrL & _ & _).
  pose proof (Q6AsmSupport14.zr_iterloop_compose14 k c qT q' K _ HI HLq) as HLoop.
  destruct (Nat.lt_ge_cases j' 3) as [J3 | J3].
  - assert (HL : Z.of_nat (length (ZReproQ6A.br_stream (UB.Spec.PngModel.Inflate.q_br q'))) < 3).
    { rewrite Hs, length_firstn. cbn [length J1FrameE2.mark]. lia. }
    destruct (RtStall.nb_starve 3 (UB.Spec.PngModel.Inflate.q_br q') Hwf ltac:(lia) HL) as (b' & Enb & Wb' & Vb' & Sb').
    assert (Es0 : UB.Spec.PngModel.Inflate14.inf_step14 c q' = UB.Spec.PngModel.Inflate.InfLeave
      (UB.Spec.PngModel.Inflate.qset_br q' b')).
    { rewrite (RtStallTD.step_td c q' Hc Hm). unfold UB.Spec.PngModel.Inflate.inf_TYPEDO. cbv zeta. rewrite Hl.
      change (negb (0 =? 0)) with false. cbv iota. rewrite Enb. reflexivity. }
    destruct (I3TopSR.s5_flush_td_raw iwb F room k q' b' Hr Hb Hlen Hrm HI Hm Hl Enb Vb') as (w' & EL & Hbr & Hiw).
    exists (k + K)%nat, qL, (wbr w' b').
    split; [exact HLoop|]. split; [rewrite HrL; exact Hr0|].
    split; [exact (I3TopSR.lvs_td c qT k q' _ b' Hcr HI Es0 Hm Hl Enb Vb')|]. split; [exact EL|].
    pose proof Hbr as (_ & _ & _ & Hhv & _). split; [rewrite Hhv; exact Vb'|].
    pose proof (proj1 (proj1 Hiw)) as Hrel.
    split; [change (ir_ret (w_r w') = Z_OK); rewrite (I3TopSZ.rel_ret w' q' Hrel), Hr0; reflexivity|].
    assert (Mw : is_mode (w_s w') = TYPE \/ is_mode (w_s w') = TYPEDO).
    { rewrite (inv_mode w' q' Hiw). unfold UB.Spec.PngModel.Inflate.q_mode. destruct Hm as [E|E]; rewrite E; [left |
      right]; reflexivity. }
    split; [change (~ I3bOffS.E4 (w_s w')); unfold I3bOffS.E4, I3bOffS.E4b; destruct Mw as [E|E]; rewrite E;
            discriminate|].
    split; [change (is_mode (w_s w') <> MEM); destruct Mw as [E|E]; rewrite E; discriminate|].
    change (arr_slice (ic_outbuf (w_c w')) 0 (ir_put (w_r w')) = Xk). rewrite (I3TopSZ.rel_out w' q' Hrel).
    exact Hx.
  - assert (HF : UB.Spec.PngModel.Inflate.n_flush c <> UB.Spec.PngModel.Inflate.Z_TREES) by (destruct Hc as [_ HT];
    exact HT).
    pose proof Hs as Hs3. rewrite (RtStall3.mark_split j' ltac:(lia)) in Hs3.
    destruct (RtStall2.typedo_mark c q' (j' - 3) HF Hl Hwf Hs3) as (q2 & E2 & W2 & S2 & M2 & L2 & TL2 & TB2 & Fr2).
    destruct Fr2 as (Fob & _ & _ & Fret & _).
    assert (Es : UB.Spec.PngModel.Inflate14.inf_step14 c q' = UB.Spec.PngModel.Inflate.InfCont q2) by (rewrite
      (RtStallTD.step_td c q' Hc Hm); exact E2).
    assert (Hz2 : ZReproQ6A.br_stream (UB.Spec.PngModel.Inflate.q_br q2) = repeat false (length (ZReproQ6A.br_stream
      (UB.Spec.PngModel.Inflate.q_br q2))))
      by (rewrite S2, repeat_length; reflexivity).
    assert (Ht0 : Base.c_bits (UB.Spec.PngModel.Inflate.tbl_of (UB.Spec.PngModel.Inflate.q_st q2)
      UB.Spec.PngModel.Inflate.TRlenfix 0) = 7) by exact RtStall2.lenfix0_bits.
    assert (HL2 : Z.of_nat (length (ZReproQ6A.br_stream (UB.Spec.PngModel.Inflate.q_br q2)))
                  < Base.c_bits (UB.Spec.PngModel.Inflate.tbl_of (UB.Spec.PngModel.Inflate.q_st q2)
                    UB.Spec.PngModel.Inflate.TRlenfix 0)).
    { rewrite Ht0, S2, repeat_length. apply (Nat2Z.inj_lt _ 7). lia. }
    assert (HL3 : Base.c_bits (UB.Spec.PngModel.Inflate.tbl_of (UB.Spec.PngModel.Inflate.q_st q2)
      UB.Spec.PngModel.Inflate.TRlenfix 0) <= 32) by (rewrite Ht0; lia).
    destruct (RtStall.fetch_starve0 (UB.Spec.PngModel.Inflate.tbl_of (UB.Spec.PngModel.Inflate.q_st q2)
      UB.Spec.PngModel.Inflate.TRlenfix) 9 (UB.Spec.PngModel.Inflate.q_br q2) W2 ltac:(lia) Hz2 HL2 HL3)
      as (b' & Ef & Wb' & Vb' & Sb').
    assert (Hv6 : ZBitsIn.br_have (UB.Spec.PngModel.Inflate.q_br q2) < 6).
    { pose proof (ZReproQ6A.br_stream_length (UB.Spec.PngModel.Inflate.q_br q2) W2) as BL. pose proof W2 as (Hb2 & _ &
      Hv & _).
      rewrite S2, repeat_length in BL.
      assert (Bj : Z.of_nat (j' - 3) <= 6) by (apply (Nat2Z.inj_le _ 6); lia). lia. }
    rewrite <- TL2, <- TB2 in Ef.
    set (q3 := UB.Spec.PngModel.Inflate.qmode q2 UB.Spec.PngModel.Inflate.M_LEN).
    assert (Hlen3 : (length (ZReproQ6A.br_stream (UB.Spec.PngModel.Inflate.q_br q3)) < 7)%nat)
      by (change (UB.Spec.PngModel.Inflate.q_br q3) with (UB.Spec.PngModel.Inflate.q_br q2); rewrite S2, repeat_length;
        lia).
    assert (Hz3 : ZReproQ6A.br_stream (UB.Spec.PngModel.Inflate.q_br q3) = repeat false (length (ZReproQ6A.br_stream
      (UB.Spec.PngModel.Inflate.q_br q3))))
      by (change (UB.Spec.PngModel.Inflate.q_br q3) with (UB.Spec.PngModel.Inflate.q_br q2); rewrite S2, repeat_length;
        reflexivity).
    destruct (RtStall2.len_starve14 q3 W2 Hv6 TL2 TB2 Hz3 Hlen3) as (b3 & E3 & _).
    assert (Es2 : UB.Spec.PngModel.Inflate14.inf_step14 c q2 = UB.Spec.PngModel.Inflate.InfLeave
      (UB.Spec.PngModel.Inflate.qset_br (UB.Spec.PngModel.Inflate.qset_st q3 (UB.Spec.PngModel.Inflate.set_back
      (UB.Spec.PngModel.Inflate.q_st q3) 0)) b3)).
    { rewrite (RtStall3.step_len_ c q2 M2). unfold UB.Spec.PngModel.Inflate14.inf_LEN_14. fold q3. exact E3. }
    assert (HI2 : UB.Spec.PngModel.Inflate14.inf_iter14 (k + 1) c qT = Some q2).
    { rewrite (Inflate14Iter.inf_iter14_add k 1 c qT q' HI). cbn [UB.Spec.PngModel.Inflate14.inf_iter14]. rewrite Es.
      reflexivity. }
    destruct (I3TopSR.s5_flush_len_raw iwb F room k q' q2 b' Hr Hb Hlen Hrm HI Hm Es M2 Hv6 Ef Vb')
      as (w2 & wl & EL & Hbr & Ec & Ep & Er & Hi2 & Hml).
    exists (k + K)%nat, qL, wl.
    split; [exact HLoop|]. split; [rewrite HrL; exact Hr0|].
    split; [exact (lvs_len_ c qT (k + 1) q2 _ b' HI2 Es2 M2 Hv6 Ef Vb')|]. split; [exact EL|].
    pose proof Hbr as (_ & _ & _ & Hhv & _). split; [rewrite Hhv; exact Vb'|].
    pose proof (proj1 (proj1 Hi2)) as Hrel.
    split; [rewrite Er, (I3TopSZ.rel_ret w2 q2 Hrel), Fret, Hr0; reflexivity|].
    split; [unfold I3bOffS.E4, I3bOffS.E4b; rewrite Hml; discriminate|].
    split; [rewrite Hml; discriminate|].
    rewrite Ec, Ep, (I3TopSZ.rel_out w2 q2 Hrel), Fob. exact Hx.
Qed.

Theorem zi_flush_raw : forall iwb F room k q' j' Xk,
  iwb_raw iwb ->
  Forall (fun b => 0 <= b < 256) F ->
  zlength F + 4 < rt_bud ->
  zlength Xk <= room < 2 ^ 64 ->
  UB.Spec.PngModel.Inflate14.inf_iter14 k (UB.Spec.PngModel.Inflate.inf_ctx (rt_argsW iwb F room))
    (UB.Spec.PngModel.Inflate.qmode (UB.Spec.PngModel.Inflate.inf_st0 (rt_argsW iwb F room))
    UB.Spec.PngModel.Inflate.M_TYPEDO) = Some q' ->
  UB.Spec.PngModel.Inflate.h_mode (UB.Spec.PngModel.Inflate.s_hdr (UB.Spec.PngModel.Inflate.q_st q')) =
    UB.Spec.PngModel.Inflate.M_TYPE \/ UB.Spec.PngModel.Inflate.h_mode (UB.Spec.PngModel.Inflate.s_hdr
    (UB.Spec.PngModel.Inflate.q_st q')) = UB.Spec.PngModel.Inflate.M_TYPEDO ->
  UB.Spec.PngModel.Inflate.h_last (UB.Spec.PngModel.Inflate.s_hdr (UB.Spec.PngModel.Inflate.q_st q')) = 0 ->
  ZBitsIn.br_wf (UB.Spec.PngModel.Inflate.q_br q') ->
  ZReproQ6A.br_stream (UB.Spec.PngModel.Inflate.q_br q') = firstn j' J1FrameE2.mark ->
  (j' <= 9)%nat ->
  UB.Spec.PngModel.Inflate.ob_slice (UB.Spec.PngModel.Inflate.q_ob q') 0 (UB.Spec.PngModel.Inflate.o_put
    (UB.Spec.PngModel.Inflate.q_ob q')) = Xk ->
  UB.Spec.PngModel.Inflate.q_ret q' = Base.Z_OK ->
  forall (ptr : Type) (p : ptr) a, exists i1 msg rc,
  zi_step (iW [] p iwb) F room (Some a) = (i1, zlength F, Xk, rc, msg) /\ (rc = Z_OK \/ rc = Z_BUF_ERROR).
Proof.
  intros iwb F room k q' j' Xk Hr Hb HF4 Hroom HI Hm Hl Hwf Hs Hj' Hx Hr0 ptr p a.
  assert (Hlen : zlength F < rt_bud) by lia. assert (Hrm : 0 <= room < 2 ^ 64) by (pose proof (zlength_nonneg Xk); lia). assert (Hk : iwb_ok iwb) by (right; left; exact Hr).
  destruct (raw_stall iwb F room k q' j' Xk Hr Hb HF4 Hroom HI Hm Hl Hwf Hs Hj' Hx Hr0) as (K & qL & wl & _ & _ & _ & EL & Hv & Hret & _ & Hmem & Hxs).
  exact (call_of_leave iwb F room Xk wl Hk Hb HF4 Hrm EL Hv Hret Hmem Hxs ptr p a).
Qed.

Theorem futW_flush_raw : forall iwb F room k q' j' Xk,
  iwb_raw iwb ->
  Forall (fun b => 0 <= b < 256) F ->
  zlength F + 4 < rt_bud ->
  zlength Xk <= room < 2 ^ 64 ->
  UB.Spec.PngModel.Inflate14.inf_iter14 k (UB.Spec.PngModel.Inflate.inf_ctx (rt_argsW iwb F room))
    (UB.Spec.PngModel.Inflate.qmode (UB.Spec.PngModel.Inflate.inf_st0 (rt_argsW iwb F room))
    UB.Spec.PngModel.Inflate.M_TYPEDO) = Some q' ->
  UB.Spec.PngModel.Inflate.h_mode (UB.Spec.PngModel.Inflate.s_hdr (UB.Spec.PngModel.Inflate.q_st q')) =
    UB.Spec.PngModel.Inflate.M_TYPE \/ UB.Spec.PngModel.Inflate.h_mode (UB.Spec.PngModel.Inflate.s_hdr
    (UB.Spec.PngModel.Inflate.q_st q')) = UB.Spec.PngModel.Inflate.M_TYPEDO ->
  UB.Spec.PngModel.Inflate.h_last (UB.Spec.PngModel.Inflate.s_hdr (UB.Spec.PngModel.Inflate.q_st q')) = 0 ->
  ZBitsIn.br_wf (UB.Spec.PngModel.Inflate.q_br q') ->
  ZReproQ6A.br_stream (UB.Spec.PngModel.Inflate.q_br q') = firstn j' J1FrameE2.mark ->
  (j' <= 9)%nat ->
  UB.Spec.PngModel.Inflate.ob_slice (UB.Spec.PngModel.Inflate.q_ob q') 0 (UB.Spec.PngModel.Inflate.o_put
    (UB.Spec.PngModel.Inflate.q_ob q')) = Xk ->
  UB.Spec.PngModel.Inflate.q_ret q' = Base.Z_OK ->
  forall W, 0 <= W -> RtEntry.RtDistW2 W (UB.Spec.PngModel.Inflate.inf_ctx (rt_argsW iwb F room))
    (UB.Spec.PngModel.Inflate.qmode (UB.Spec.PngModel.Inflate.inf_st0 (rt_argsW iwb F room))
    UB.Spec.PngModel.Inflate.M_TYPEDO) ->
  ZWinD.FutOK W Z_NO_FLUSH (w0W iwb F room).
Proof.
  intros iwb F room k q' j' Xk Hr Hb HF4 Hroom HI Hm Hl Hwf Hs Hj' Hx Hr0 W HW0 HD.
  assert (Hlen : zlength F < rt_bud) by lia. assert (Hrm : 0 <= room < 2 ^ 64) by (pose proof (zlength_nonneg Xk); lia).
    assert (Hk : iwb_ok iwb) by (right; left; exact Hr). set (c := UB.Spec.PngModel.Inflate.inf_ctx (rt_argsW iwb F
    room)) in *. set (qT := UB.Spec.PngModel.Inflate.qmode (UB.Spec.PngModel.Inflate.inf_st0 (rt_argsW iwb F room))
    UB.Spec.PngModel.Inflate.M_TYPEDO) in *.
  pose proof (entry_ctxW iwb F room) as Hcr.
  destruct (raw_stall iwb F room k q' j' Xk Hr Hb HF4 Hroom HI Hm Hl Hwf Hs Hj' Hx Hr0) as (K & qL & wl & HLoop & HretL & Hlv & EL & _ & _ & Hn4 & _ & _).
  pose proof (I3Raw.entry_invR iwb F room Hr Hb Hlen ltac:(lia)) as Hinv.   (*          the U form's room < 2^64 *)
  pose proof (I3bFastS.refW_of_rtS W c qT K qL (I3Raw.w1R iwb F room) HW0 Hcr Hinv HLoop HretL Hlv HD) as HR1.
  pose proof (s0W_facts iwb) as (Hm0 & _).
  assert (HRW : I3bBaseW.RefW W (w0W iwb F room)).
  { apply (I3bComp.refW_back W _ (I3Raw.w1R iwb F room) (I3Raw.dispatch_w0R iwb F room Hr)); [| | exact HR1].
    - unfold w0W, W1M. rewrite s0W_entry. exact Hm0.
    - unfold I3Raw.w1R, W1M. rewrite I3Raw.s1R_entry. reflexivity. }
  pose proof (pinv_w0W iwb F room Hk Hb Hlen ltac:(lia)) as PI.   (*          the U form's room < 2^64 *)
  pose proof PI as ((HNI & HNO) & _).
  assert (WN15 : arr_len (is_window (s0W iwb)) <= 32768).
  { pose proof PI as (_ & LR & _). apply LRNGq_iff in LR. destruct LR as (_ & _ & _ & WI & _).
    unfold WINV in WI. destruct WI as (_ & Wb & _ & _).
    pose proof (s0W_facts iwb) as (_ & _ & _ & _ & _ & Hwbs & _).
    unfold w0W, W1M in Wb. rewrite s0W_entry in Wb. cbn [w_s wset_r] in Wb.
    destruct Wb as [Wb | Wb]; rewrite Wb; [lia|]. rewrite Hwbs.
    assert (Hib : iwbits iwb = - iwb) by (unfold iwbits; destruct (Z.ltb_spec iwb 0); [reflexivity | unfold iwb_raw in Hr; lia]).
    rewrite Hib. unfold iwb_raw in Hr.
    pose proof (Z.pow_le_mono_r 2 (- iwb) 15 ltac:(lia) ltac:(lia)). lia. }
  assert (Ho0 : is_offset (w_s (w0W iwb F room)) <= W).
  { pose proof (RtInit.rt_stW_fields iwb Hk) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fo).
    assert (E : is_offset (w_s (w0W iwb F room)) = is_offset (w_s (I3Raw.w1R iwb F room)))
      by (unfold w0W, I3Raw.w1R, W1M; rewrite s0W_entry, I3Raw.s1R_entry; cbn [w_s]; rewrite iset_mode_off; reflexivity).
    rewrite E, (I3bBrAll.inv_offset _ _ Hinv). unfold qT. rewrite (rt_q0_eqW iwb F room Hk).
    cbn [UB.Spec.PngModel.Inflate.q_st UB.Spec.PngModel.Inflate.qmode UB.Spec.PngModel.Inflate.qset_st
      UB.Spec.PngModel.Inflate.set_mode UB.Spec.PngModel.Inflate.s_cur]. rewrite Fo. exact HW0. }
  exact (I3bBaseS2.futS2 W _ _ _ _ (w0W iwb F room) _ HNI HNO WN15 PI HRW EL Hn4 Ho0).
Qed.

Theorem baseD_flush_raw : forall (ptr : Type) (p : ptr) iwb F Xk W, iwb_raw iwb ->
  Forall (fun b => 0 <= b < 256) F -> zlength F + 4 < rt_bud -> 0 <= W ->
  (forall room, zlength Xk <= room < 2 ^ 64 -> exists k q' j',
     UB.Spec.PngModel.Inflate14.inf_iter14 k (UB.Spec.PngModel.Inflate.inf_ctx (rt_argsW iwb F room))
       (UB.Spec.PngModel.Inflate.qmode (UB.Spec.PngModel.Inflate.inf_st0 (rt_argsW iwb F room))
       UB.Spec.PngModel.Inflate.M_TYPEDO) = Some q'
     /\ (UB.Spec.PngModel.Inflate.h_mode (UB.Spec.PngModel.Inflate.s_hdr (UB.Spec.PngModel.Inflate.q_st q')) =
       UB.Spec.PngModel.Inflate.M_TYPE \/ UB.Spec.PngModel.Inflate.h_mode (UB.Spec.PngModel.Inflate.s_hdr
       (UB.Spec.PngModel.Inflate.q_st q')) = UB.Spec.PngModel.Inflate.M_TYPEDO)
     /\ UB.Spec.PngModel.Inflate.h_last (UB.Spec.PngModel.Inflate.s_hdr (UB.Spec.PngModel.Inflate.q_st q')) = 0
     /\ ZBitsIn.br_wf (UB.Spec.PngModel.Inflate.q_br q') /\ ZReproQ6A.br_stream (UB.Spec.PngModel.Inflate.q_br q') =
       firstn j' J1FrameE2.mark /\ (j' <= 9)%nat
     /\ UB.Spec.PngModel.Inflate.ob_slice (UB.Spec.PngModel.Inflate.q_ob q') 0 (UB.Spec.PngModel.Inflate.o_put
       (UB.Spec.PngModel.Inflate.q_ob q')) = Xk /\ UB.Spec.PngModel.Inflate.q_ret q' = Base.Z_OK
     /\ RtEntry.RtDistW2 W (UB.Spec.PngModel.Inflate.inf_ctx (rt_argsW iwb F room)) (UB.Spec.PngModel.Inflate.qmode
       (UB.Spec.PngModel.Inflate.inf_st0 (rt_argsW iwb F room)) UB.Spec.PngModel.Inflate.M_TYPEDO)) ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.UB.R2W.ZS2n.BaseD W (iW [] p iwb) F Xk.
Proof.
  intros ptr p iwb F Xk W Hr Hb HF4 HW0 HR Rz HRz.
  destruct (HR Rz HRz) as (k & q' & j' & HI & Hm & Hl & Hwf & Hs & Hj' & Hx & Hr0 & HD).
  assert (HF : ZWinD.FutOK W Z_NO_FLUSH (w0W iwb F Rz)) by (eapply futW_flush_raw; eassumption).
  rewrite <- (I3bComp.cs_w0W ptr p iwb F Rz Hb) in HF. exact HF.
Qed.

End RtBudS.
