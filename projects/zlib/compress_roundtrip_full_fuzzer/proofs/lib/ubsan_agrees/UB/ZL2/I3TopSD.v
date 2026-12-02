(* U twin of               (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(*                           (round B of the 1.4 top, P3 split,           s1 /               ): rt14 REPLACE over
          's twp3b text; the proof walks zlib 1.4 (ZRepro14.zr_inf_call14, inf_step14 / inf_iter14 / inf_LEN14 and their
   twins ZReproQ6I14, Inflate14Iter, Q6AsmSupport14, RtStall2.len_starve14; RefW's bits < 8).  Edits marked [14]. *)
(** * ZL2.I3TopSD — piece (b6) of IH3 (iii), part 6: the distance bound at the slow machine for the one call on a
    flush-point prefix of a zlib stream (pc-inflate,           ;       ). [baseD_flush_zl]: BaseD31 at 2^w (the
    stream's window) for the call at the fresh handle on the first n bytes, at every room from the length of Xk:
    - RT: its run up to the stall with link 1's RtDistW2 (I3bL1/RtTopPZr), the stall (I3bL1/RtStall3), the call
      leaves with Z_OK;
    - the reference machine: RefW from RT (ZL2/I3bFastS), the leave pairing from the starving arms
      (BridgeW/Infl/ILoopSL), the reference leave at TYPE or LEN (ZL2/I3TopS);
    - the slow machine: FutOK (ZL2/I3bBaseS.futS), the offset 0 at the start. *)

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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.UB.ZL2.I3Init.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.UB.ZL2.I3Top.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.UB.ZL2.I3TopS.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.UB.ZL2.J1Frame.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.UB.ZL2.J1FrameE2.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.UB.ZL2.RtGlueIface.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.UB.ZL2.RtGlueJ1.   (*          UB twin *)
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.UB.ZL2.I4bS2l31.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.UB.ZL2.I3bComp.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.UB.ZL2.I3bFastS.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.UB.ZL2.I3bBaseS.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.UB.ZL2.I3bBaseW.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.UB.ZReproL0E.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.UB.ZReproQ6I.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.UB.ZReproQ6A.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.UB.Q6AsmSupport.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees Require DeflateSpec.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.UB.ZReproQ6I14.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.UB.Q6AsmSupport14.   (* [14] *)
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.UB.Spec.PngModel.Inflate14Iter.   (* [14] *)
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.UB.I3bL1.RtStall.   (*          UB twin *)
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.UB.I3bL1.RtStall2.   (*          UB twin *)
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.UB.I3bL1.RtStall3.   (*          UB twin *)
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.UB.I3bL1.RtTopZ.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.UB.I3bL1.RtTopPZr.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.UB.I3bL1.RtInit.
Local Open Scope Z_scope.

Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Theorem baseD_flush_zl : forall w enc X iwb n B T m j Xk,
  J1Frame.J1Frame J1Frame.J1Zlib w enc X -> RtGlueIface.rt_iwb_ok J1Frame.J1Zlib w iwb ->
  zlength enc <= (rt_bud - 6) -> (2 <= n)%nat ->
  Bits.bytes_bits (firstn (n - 2) (skipn 2 enc)) = B ++ T ->
  J1FrameE2.dec_nb m (B ++ T) [] = Some (T, Xk) -> (j <= 10)%nat -> T = firstn j J1FrameE2.mark ->
  iwb_zga iwb -> hdr_ok iwb (firstn n enc) ->
  forall (ptr : Type) (p : ptr), OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.UB.R2W.ZS2n.BaseD (2 ^ J1Frame.j1_weff w) (iW [] p iwb) (firstn n enc) Xk.
Proof.
  intros w enc X iwb n B T m j Xk HJ Hiwb Henc Hn2 Hbits Hnb Hj ET Hz Hgz ptr p Rz HRz.
  set (F := firstn n enc) in *.
  pose proof (RtGlueJ1.j1_frame_bytes _ w enc X HJ) as HbE.
  assert (Hb : Forall (fun b => 0 <= b < 256) F).
  { unfold F. pose proof HbE as HB2. rewrite <- (firstn_skipn n enc) in HB2.
    apply Forall_app in HB2 as [HB3 _]. exact HB3. }
  assert (HFl : zlength F <= zlength enc) by (unfold F, zlength; rewrite length_firstn; lia).
  assert (Hlen : zlength F < rt_bud) by lia.
  assert (Hrm : 0 <= Rz < 2 ^ 64) by (pose proof (zlength_nonneg Xk); lia).
  pose proof (RtInit.j1_weff_range J1Frame.J1Zlib w (proj1 HJ)) as [Hweff _].
  set (W := 2 ^ J1Frame.j1_weff w).
  assert (HW0 : 0 <= W) by (apply Z.pow_nonneg; lia).
  destruct (RtTopPZr.rt_flush_zl_run w enc X iwb n B T m j Xk HJ Hiwb Henc Hn2 Hbits Hnb Hj ET Rz HRz)
    as (k & q' & j' & HI & Hm & Hl & Hwf & Hs & Hj' & Hx & Hr & HD).
  fold F in HI, HD.
  set (c := RI.inf_ctx (rt_argsW iwb F Rz)) in *.
  set (q0 := RI.inf_st0 (rt_argsW iwb F Rz)) in *.
  assert (Hc : ZReproL0E.zr_cflush_ok c) by exact (RtTopZ.rt_ctx_ok iwb F Rz).
  pose proof (entry_ctxW iwb F Rz) as Hcr.
  (* the stall: RT's loop leaves with Z_OK, the leave pairing, the reference leave *)
  assert (HC : exists K qL wl, RI14.inf_loop14 K c q0 = Some (RI.InfLeave qL) /\ RI.q_ret qL = RBa.Z_OK
               /\ LVSb c q0 /\ inf_loop ivar_ref Z_NO_FLUSH (w0W iwb F Rz) = (SLeave, wl)
               /\ (is_mode (w_s wl) = TYPE \/ is_mode (w_s wl) = LEN)).
  { destruct (RtStall3.stall_from_type c q' j' Hc Hm Hl Hwf Hs Hj') as (K & qL & HLq & HrL & _ & _).
    pose proof (Q6AsmSupport14.zr_iterloop_compose14 k c q0 q' K _ HI HLq) as HLoop.
    destruct (Nat.lt_ge_cases j' 3) as [J3 | J3].
    - (* TYPEDO starves *)
      assert (HL : Z.of_nat (length (ZReproQ6A.br_stream (RI.q_br q'))) < 3).
      { rewrite Hs, length_firstn. cbn [length J1FrameE2.mark]. lia. }
      destruct (RtStall.nb_starve 3 (RI.q_br q') Hwf ltac:(lia) HL) as (b' & Enb & Wb' & Vb' & Sb').
      assert (Es0 : RI14.inf_step14 c q' = RI.InfLeave (RI.qset_br q' b')).
      { rewrite (ZReproQ6I14.zr_step_at_type14 c q' Hc Hm). unfold RI.inf_TYPEDO. cbv zeta. rewrite Hl.
        change (negb (0 =? 0)) with false. cbv iota. rewrite Enb. reflexivity. }
      destruct (s5_flush_type iwb F Rz k q' b' Hz Hb Hlen Hrm Hgz HI Hm Hl Enb Vb') as (w' & EL & Hbr & Hiw).
      exists (k + K)%nat, qL, (wbr w' b').
      split; [exact HLoop|]. split; [rewrite HrL; exact Hr|].
      split; [exact (lvs_type c q0 k q' _ b' Hcr HI Es0 Hm Hl Enb Vb')|]. split; [exact EL|].
      left. unfold wbr. cbn [IS.w_s IS.wset_r]. rewrite (inv_mode w' q' Hiw). unfold RI.q_mode. rewrite Hm.
      reflexivity.
    - (* the fixed arm, then LEN starves *)
      assert (HF : RI.n_flush c <> RI.Z_TREES) by (destruct Hc as [_ HT]; exact HT).
      rewrite (RtStall3.mark_split j' ltac:(lia)) in Hs.
      destruct (RtStall2.typedo_mark c q' (j' - 3) HF Hl Hwf Hs) as (q2 & E2 & W2 & S2 & M2 & L2 & TL2 & TB2 & Fr2).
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
      (* RT leaves from q2 *)
      set (q3 := RI.qmode q2 RI.M_LEN).
      assert (Hlen3 : (length (ZReproQ6A.br_stream (RI.q_br q3)) < 7)%nat)
        by (change (RI.q_br q3) with (RI.q_br q2); rewrite S2, repeat_length; lia).
      assert (Hz3 : ZReproQ6A.br_stream (RI.q_br q3) = repeat false (length (ZReproQ6A.br_stream (RI.q_br q3))))
        by (change (RI.q_br q3) with (RI.q_br q2); rewrite S2, repeat_length; reflexivity).
      destruct (RtStall2.len_starve14 q3 W2 Hv6 TL2 TB2 Hz3 Hlen3) as (b3 & E3 & _).
      assert (Es2 : RI14.inf_step14 c q2 = RI.InfLeave (RI.qset_br (RI.qset_st q3 (RI.set_back (RI.q_st q3) 0)) b3)).
      { rewrite (RtStall3.step_len_ c q2 M2). unfold RI14.inf_LEN_14. fold q3. exact E3. }
      assert (HI2 : RI14.inf_iter14 (k + 1) c q0 = Some q2).
      { rewrite (Inflate14Iter.inf_iter14_add k 1 c q0 q' HI). cbn [RI14.inf_iter14]. rewrite Es. reflexivity. }
      destruct (s5_flush_len iwb F Rz k q' q2 b' Hz Hb Hlen Hrm Hgz HI Hm Es M2 Hv6 Ef Vb')
        as (w2 & wl & EL & Hbr & Ec & Ep & Er & Hi2 & Hml).
      exists (k + K)%nat, qL, wl.
      split; [exact HLoop|]. split; [rewrite HrL; exact Hr|].
      split; [exact (lvs_len_ c q0 (k + 1) q2 _ b' HI2 Es2 M2 Hv6 Ef Vb')|]. split; [exact EL|].
      right. exact Hml. }
  destruct HC as (K & qL & wl & HLoop & HretL & Hlv & EL & Hmode).
  (* RefW at the reference start *)
  pose proof (entry_invW iwb F Rz Hz Hb Hlen ltac:(lia) Hgz) as Hinv.   (*          the U form's room < 2^64 *)
  pose proof (I3bFastS.refW_of_rtS W c q0 K qL (w0W iwb F Rz) HW0 Hcr Hinv HLoop HretL Hlv HD) as HRW.
  (* pinv and the window *)
  pose proof (pinv_w0W iwb F Rz (iwb_zga_ok iwb Hz) Hb Hlen ltac:(lia)) as PI.   (*          the U form's room < 2^64 *)
  pose proof PI as ((HNI & HNO) & _).
  assert (WN15 : arr_len (is_window (s0W iwb)) <= 32768).
  { pose proof PI as (_ & LR & _). apply LRNGq_iff in LR. destruct LR as (_ & _ & _ & WI & _).
    unfold WINV in WI. destruct WI as (_ & Wb & _ & _).
    pose proof (iwb_zga_wbits iwb Hz) as Hwb.
    pose proof (s0W_facts iwb) as (_ & _ & _ & _ & _ & Hwbs & _).
    unfold w0W, W1M in Wb. rewrite s0W_entry in Wb. cbn [w_s wset_r] in Wb.
    destruct Wb as [Wb | Wb]; rewrite Wb; [lia|]. rewrite Hwbs.
    destruct Hwb as [E|E]; [rewrite E; lia|]. pose proof (Z.pow_le_mono_r 2 (iwbits iwb) 15 ltac:(lia) ltac:(lia)). lia. }
  (* the offset at the start *)
  assert (Ho0 : is_offset (w_s (w0W iwb F Rz)) <= W).
  { pose proof (RtInit.rt_stW_fields iwb (iwb_zga_ok iwb Hz)) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fo).
    rewrite (I3bBrAll.inv_offset _ _ Hinv). rewrite (rt_q0_eqW iwb F Rz (iwb_zga_ok iwb Hz)).
    cbn [RI.q_st]. rewrite Fo. exact HW0. }
  pose proof (I3bBaseS.futS W _ _ _ _ (w0W iwb F Rz) _ HNI HNO WN15 PI HRW EL Hmode Ho0) as HF.
  rewrite <- (I3bComp.cs_w0W ptr p iwb F Rz Hb) in HF. exact HF.
Qed.

End RtBudS.
