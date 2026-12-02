(* U twin of                (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(*                           (round B of the 1.4 top, P3 split,           s1 /               ): rt14 REPLACE over
          's twp3b text; the proof walks zlib 1.4 (ZRepro14.zr_inf_call14, inf_step14 / inf_iter14 / inf_LEN14 and their
   twins ZReproQ6I14, Inflate14Iter, Q6AsmSupport14, RtStall2.len_starve14; RefW's bits < 8).  Edits marked [14]. *)
(** * ZL2.I3TopSRb — the second half of ZL2/I3TopSR (split by                     ): the call and the
    distance bound at raw windowBits from RT's run. *)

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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.UB.ZlibSpec.zmodel.InflateInv.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.UB.ZlibSpec.zmodel.InflateInvCall.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.UB.ZlibSpec.zmodel.InflateInvApi.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZlibSpec.zmodel Require Import InflateInvW.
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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.UB.BridgeW.Infl.ILoopSL.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.GzI Require Import IRealS.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.UB.GzI.IRealSU.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.UB.R2.ZRun.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.UB.R2.ZS2a.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.UB.R2.ZS2f.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.UB.R2.ZS2iH.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.UB.R2.ZS2m.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.UB.R2.ZTrack.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.UB.R2W.ZWinD.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.UB.ZL2.I3Init.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.UB.ZL2.I3Top.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.UB.ZL2.I3TopS.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.UB.ZL2.I3TopS2.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.UB.ZL2.J1FrameE2.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.UB.ZL2.I4bS2l31.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.UB.ZL2.I3bComp.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.UB.ZL2.I3TopSZ.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.UB.ZL2.I3Raw.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.UB.ZL2.I3TopSR.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.UB.ZL2.I3bFastS.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.UB.ZL2.I3bBaseS2.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.UB.ZL2.I3bBaseW.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.UB.ZL2.I3bBrAll.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.UB.ZL2.I3bOffS.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.UB.ZReproL0E.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.UB.ZReproQ6I.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.UB.ZReproQ6A.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.UB.Q6AsmSupport.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.UB.ZReproQ6I14.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.UB.Q6AsmSupport14.   (* [14] *)
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.UB.Spec.PngModel.Inflate14Iter.   (* [14] *)
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.UB.I3bL1.RtEntry.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.UB.I3bL1.RtStall.   (*          UB twin *)
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.UB.I3bL1.RtStall2.   (*          UB twin *)
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.UB.I3bL1.RtStall3.   (*          UB twin *)
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.UB.I3bL1.RtStallTD.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.UB.I3bL1.RtTopZ.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.UB.I3bL1.RtInit.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

(** ** The call and the bound, from RT's run *)

(** A mode update keeps the offset; a rewrite, so that no conversion unfolds the fresh state. *)
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.UB.RtBud.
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
    rewrite (ZS2f.inflate_p_unf ivar_ref ans (s0W iwb) (mkZCall F room (z0W iwb)) Z_NO_FLUSH Hchk).
    rewrite (ZS2m.cs_W1M (s0W iwb) (mkZCall F room (z0W iwb))).
    change (InflateInvApi.W1M (s0W iwb) (icall_of_zcall (mkZCall F room (z0W iwb)))) with (w0W iwb F room).
    rewrite EL. reflexivity. }
  exact (zi_step_ok ptr (iW [] p iwb) F room Xk wl (iWw ptr p iwb) Hok Ep Hret Hmem Hnext Hxs a).
Qed.

Lemma raw_stall : forall iwb F room k q' j' Xk,
  iwb_raw iwb ->
  Forall (fun b => 0 <= b < 256) F ->
  zlength F + 4 < rt_bud ->
  zlength Xk <= room < 2 ^ 64 ->
  RI14.inf_iter14 k (RI.inf_ctx (rt_argsW iwb F room)) (RI.qmode (RI.inf_st0 (rt_argsW iwb F room)) RI.M_TYPEDO) = Some q' ->
  RI.h_mode (RI.s_hdr (RI.q_st q')) = RI.M_TYPE \/ RI.h_mode (RI.s_hdr (RI.q_st q')) = RI.M_TYPEDO ->
  RI.h_last (RI.s_hdr (RI.q_st q')) = 0 ->
  ZBitsIn.br_wf (RI.q_br q') ->
  ZReproQ6A.br_stream (RI.q_br q') = firstn j' J1FrameE2.mark ->
  (j' <= 9)%nat ->
  RI.ob_slice (RI.q_ob q') 0 (RI.o_put (RI.q_ob q')) = Xk ->
  RI.q_ret q' = RBa.Z_OK ->
  exists K qL wl, RI14.inf_loop14 K (RI.inf_ctx (rt_argsW iwb F room)) (RI.qmode (RI.inf_st0 (rt_argsW iwb F room)) RI.M_TYPEDO) = Some (RI.InfLeave qL) /\ RI.q_ret qL = RBa.Z_OK
  /\ LVSb (RI.inf_ctx (rt_argsW iwb F room)) (RI.qmode (RI.inf_st0 (rt_argsW iwb F room)) RI.M_TYPEDO) /\ inf_loop ivar_ref Z_NO_FLUSH (w0W iwb F room) = (SLeave, wl)
  /\ ir_have (w_r wl) = 0 /\ ir_ret (w_r wl) = Z_OK /\ ~ I3bOffS.E4 (w_s wl) /\ is_mode (w_s wl) <> MEM
  /\ arr_slice (ic_outbuf (w_c wl)) 0 (ir_put (w_r wl)) = Xk.
Proof.
  intros iwb F room k q' j' Xk Hr Hb HF4 Hroom HI Hm Hl Hwf Hs Hj' Hx Hr0.
  assert (Hlen : zlength F < rt_bud) by lia. assert (Hrm : 0 <= room < 2 ^ 64) by (pose proof (zlength_nonneg Xk); lia). assert (Hk : iwb_ok iwb) by (right; left; exact Hr). set (c := RI.inf_ctx (rt_argsW iwb F room)) in *. set (qT := RI.qmode (RI.inf_st0 (rt_argsW iwb F room)) RI.M_TYPEDO) in *.
  assert (Hc : ZReproL0E.zr_cflush_ok c) by exact (RtTopZ.rt_ctx_ok iwb F room).
  pose proof (entry_ctxW iwb F room) as Hcr.
  destruct (RtStallTD.stall_from_td c q' j' Hc Hm Hl Hwf Hs Hj') as (K & qL & HLq & HrL & _ & _).
  pose proof (Q6AsmSupport14.zr_iterloop_compose14 k c qT q' K _ HI HLq) as HLoop.
  destruct (Nat.lt_ge_cases j' 3) as [J3 | J3].
  - assert (HL : Z.of_nat (length (ZReproQ6A.br_stream (RI.q_br q'))) < 3).
    { rewrite Hs, length_firstn. cbn [length J1FrameE2.mark]. lia. }
    destruct (RtStall.nb_starve 3 (RI.q_br q') Hwf ltac:(lia) HL) as (b' & Enb & Wb' & Vb' & Sb').
    assert (Es0 : RI14.inf_step14 c q' = RI.InfLeave (RI.qset_br q' b')).
    { rewrite (RtStallTD.step_td c q' Hc Hm). unfold RI.inf_TYPEDO. cbv zeta. rewrite Hl.
      change (negb (0 =? 0)) with false. cbv iota. rewrite Enb. reflexivity. }
    destruct (I3TopSR.s5_flush_td_raw iwb F room k q' b' Hr Hb Hlen Hrm HI Hm Hl Enb Vb') as (w' & EL & Hbr & Hiw).
    exists (k + K)%nat, qL, (wbr w' b').
    split; [exact HLoop|]. split; [rewrite HrL; exact Hr0|].
    split; [exact (I3TopSR.lvs_td c qT k q' _ b' Hcr HI Es0 Hm Hl Enb Vb')|]. split; [exact EL|].
    pose proof Hbr as (_ & _ & _ & Hhv & _). split; [rewrite Hhv; exact Vb'|].
    pose proof (proj1 (proj1 Hiw)) as Hrel.
    split; [change (ir_ret (w_r w') = Z_OK); rewrite (I3TopSZ.rel_ret w' q' Hrel), Hr0; reflexivity|].
    assert (Mw : is_mode (w_s w') = TYPE \/ is_mode (w_s w') = TYPEDO).
    { rewrite (inv_mode w' q' Hiw). unfold RI.q_mode. destruct Hm as [E|E]; rewrite E; [left | right]; reflexivity. }
    split; [change (~ I3bOffS.E4 (w_s w')); unfold I3bOffS.E4, I3bOffS.E4b; destruct Mw as [E|E]; rewrite E;
            discriminate|].
    split; [change (is_mode (w_s w') <> MEM); destruct Mw as [E|E]; rewrite E; discriminate|].
    change (arr_slice (ic_outbuf (w_c w')) 0 (ir_put (w_r w')) = Xk). rewrite (I3TopSZ.rel_out w' q' Hrel).
    exact Hx.
  - assert (HF : RI.n_flush c <> RI.Z_TREES) by (destruct Hc as [_ HT]; exact HT).
    pose proof Hs as Hs3. rewrite (RtStall3.mark_split j' ltac:(lia)) in Hs3.
    destruct (RtStall2.typedo_mark c q' (j' - 3) HF Hl Hwf Hs3) as (q2 & E2 & W2 & S2 & M2 & L2 & TL2 & TB2 & Fr2).
    destruct Fr2 as (Fob & _ & _ & Fret & _).
    assert (Es : RI14.inf_step14 c q' = RI.InfCont q2) by (rewrite (RtStallTD.step_td c q' Hc Hm); exact E2).
    assert (Hz2 : ZReproQ6A.br_stream (RI.q_br q2) = repeat false (length (ZReproQ6A.br_stream (RI.q_br q2))))
      by (rewrite S2, repeat_length; reflexivity).
    assert (Ht0 : RBa.c_bits (RI.tbl_of (RI.q_st q2) RI.TRlenfix 0) = 7) by exact RtStall2.lenfix0_bits.
    assert (HL2 : Z.of_nat (length (ZReproQ6A.br_stream (RI.q_br q2)))
                  < RBa.c_bits (RI.tbl_of (RI.q_st q2) RI.TRlenfix 0)).
    { rewrite Ht0, S2, repeat_length. apply (Nat2Z.inj_lt _ 7). lia. }
    assert (HL3 : RBa.c_bits (RI.tbl_of (RI.q_st q2) RI.TRlenfix 0) <= 32) by (rewrite Ht0; lia).
    destruct (RtStall.fetch_starve0 (RI.tbl_of (RI.q_st q2) RI.TRlenfix) 9 (RI.q_br q2) W2 ltac:(lia) Hz2 HL2 HL3)
      as (b' & Ef & Wb' & Vb' & Sb').
    assert (Hv6 : RB.br_have (RI.q_br q2) < 6).
    { pose proof (ZReproQ6A.br_stream_length (RI.q_br q2) W2) as BL. pose proof W2 as (Hb2 & _ & Hv & _).
      rewrite S2, repeat_length in BL.
      assert (Bj : Z.of_nat (j' - 3) <= 6) by (apply (Nat2Z.inj_le _ 6); lia). lia. }
    rewrite <- TL2, <- TB2 in Ef.
    set (q3 := RI.qmode q2 RI.M_LEN).
    assert (Hlen3 : (length (ZReproQ6A.br_stream (RI.q_br q3)) < 7)%nat)
      by (change (RI.q_br q3) with (RI.q_br q2); rewrite S2, repeat_length; lia).
    assert (Hz3 : ZReproQ6A.br_stream (RI.q_br q3) = repeat false (length (ZReproQ6A.br_stream (RI.q_br q3))))
      by (change (RI.q_br q3) with (RI.q_br q2); rewrite S2, repeat_length; reflexivity).
    destruct (RtStall2.len_starve14 q3 W2 Hv6 TL2 TB2 Hz3 Hlen3) as (b3 & E3 & _).
    assert (Es2 : RI14.inf_step14 c q2 = RI.InfLeave (RI.qset_br (RI.qset_st q3 (RI.set_back (RI.q_st q3) 0)) b3)).
    { rewrite (RtStall3.step_len_ c q2 M2). unfold RI14.inf_LEN_14. fold q3. exact E3. }
    assert (HI2 : RI14.inf_iter14 (k + 1) c qT = Some q2).
    { rewrite (Inflate14Iter.inf_iter14_add k 1 c qT q' HI). cbn [RI14.inf_iter14]. rewrite Es. reflexivity. }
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
  RI14.inf_iter14 k (RI.inf_ctx (rt_argsW iwb F room)) (RI.qmode (RI.inf_st0 (rt_argsW iwb F room)) RI.M_TYPEDO) = Some q' ->
  RI.h_mode (RI.s_hdr (RI.q_st q')) = RI.M_TYPE \/ RI.h_mode (RI.s_hdr (RI.q_st q')) = RI.M_TYPEDO ->
  RI.h_last (RI.s_hdr (RI.q_st q')) = 0 ->
  ZBitsIn.br_wf (RI.q_br q') ->
  ZReproQ6A.br_stream (RI.q_br q') = firstn j' J1FrameE2.mark ->
  (j' <= 9)%nat ->
  RI.ob_slice (RI.q_ob q') 0 (RI.o_put (RI.q_ob q')) = Xk ->
  RI.q_ret q' = RBa.Z_OK ->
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
  RI14.inf_iter14 k (RI.inf_ctx (rt_argsW iwb F room)) (RI.qmode (RI.inf_st0 (rt_argsW iwb F room)) RI.M_TYPEDO) = Some q' ->
  RI.h_mode (RI.s_hdr (RI.q_st q')) = RI.M_TYPE \/ RI.h_mode (RI.s_hdr (RI.q_st q')) = RI.M_TYPEDO ->
  RI.h_last (RI.s_hdr (RI.q_st q')) = 0 ->
  ZBitsIn.br_wf (RI.q_br q') ->
  ZReproQ6A.br_stream (RI.q_br q') = firstn j' J1FrameE2.mark ->
  (j' <= 9)%nat ->
  RI.ob_slice (RI.q_ob q') 0 (RI.o_put (RI.q_ob q')) = Xk ->
  RI.q_ret q' = RBa.Z_OK ->
  forall W, 0 <= W -> RtEntry.RtDistW2 W (RI.inf_ctx (rt_argsW iwb F room)) (RI.qmode (RI.inf_st0 (rt_argsW iwb F room)) RI.M_TYPEDO) ->
  ZWinD.FutOK W Z_NO_FLUSH (w0W iwb F room).
Proof.
  intros iwb F room k q' j' Xk Hr Hb HF4 Hroom HI Hm Hl Hwf Hs Hj' Hx Hr0 W HW0 HD.
  assert (Hlen : zlength F < rt_bud) by lia. assert (Hrm : 0 <= room < 2 ^ 64) by (pose proof (zlength_nonneg Xk); lia). assert (Hk : iwb_ok iwb) by (right; left; exact Hr). set (c := RI.inf_ctx (rt_argsW iwb F room)) in *. set (qT := RI.qmode (RI.inf_st0 (rt_argsW iwb F room)) RI.M_TYPEDO) in *.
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
    cbn [RI.q_st RI.qmode RI.qset_st RI.set_mode RI.s_cur]. rewrite Fo. exact HW0. }
  exact (I3bBaseS2.futS2 W _ _ _ _ (w0W iwb F room) _ HNI HNO WN15 PI HRW EL Hn4 Ho0).
Qed.

Theorem baseD_flush_raw : forall (ptr : Type) (p : ptr) iwb F Xk W, iwb_raw iwb ->
  Forall (fun b => 0 <= b < 256) F -> zlength F + 4 < rt_bud -> 0 <= W ->
  (forall room, zlength Xk <= room < 2 ^ 64 -> exists k q' j',
     RI14.inf_iter14 k (RI.inf_ctx (rt_argsW iwb F room)) (RI.qmode (RI.inf_st0 (rt_argsW iwb F room)) RI.M_TYPEDO) = Some q'
     /\ (RI.h_mode (RI.s_hdr (RI.q_st q')) = RI.M_TYPE \/ RI.h_mode (RI.s_hdr (RI.q_st q')) = RI.M_TYPEDO)
     /\ RI.h_last (RI.s_hdr (RI.q_st q')) = 0
     /\ ZBitsIn.br_wf (RI.q_br q') /\ ZReproQ6A.br_stream (RI.q_br q') = firstn j' J1FrameE2.mark /\ (j' <= 9)%nat
     /\ RI.ob_slice (RI.q_ob q') 0 (RI.o_put (RI.q_ob q')) = Xk /\ RI.q_ret q' = RBa.Z_OK
     /\ RtEntry.RtDistW2 W (RI.inf_ctx (rt_argsW iwb F room)) (RI.qmode (RI.inf_st0 (rt_argsW iwb F room)) RI.M_TYPEDO)) ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.UB.R2W.ZS2n.BaseD W (iW [] p iwb) F Xk.
Proof.
  intros ptr p iwb F Xk W Hr Hb HF4 HW0 HR Rz HRz.
  destruct (HR Rz HRz) as (k & q' & j' & HI & Hm & Hl & Hwf & Hs & Hj' & Hx & Hr0 & HD).
  assert (HF : ZWinD.FutOK W Z_NO_FLUSH (w0W iwb F Rz)) by (eapply futW_flush_raw; eassumption).
  rewrite <- (I3bComp.cs_w0W ptr p iwb F Rz Hb) in HF. exact HF.
Qed.

End RtBudS.
