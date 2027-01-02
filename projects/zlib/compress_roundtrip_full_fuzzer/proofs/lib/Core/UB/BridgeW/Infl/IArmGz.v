(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* U twin of                       (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(* P4 merged UB world (pc-inflate           ,                     ): live references to the other side's twins re-pointed. *)
(*                           (round B of the 1.4 top, TrArms road (A)): rt14 REPLACE; arm_HEAD_gz_ok is stated at
   RT's 1.4 HEAD (UB.Spec.PngModel.Inflate14.inf_HEAD14); its gzip branch is RT's text, so the walk is unchanged.  Edits
     marked [14]. *)
(* BridgeW twin of                       (md5                                 ), pc-inflate           , I3a; module paths only *)
(** * BridgeM.Infl.IArmGz — the gzip header, both trips (       ,           , R2 B1).

    minigzip's stream is gzip (inflateInit2 at windowBits 31: wrap 6) with a 10-byte header and FLG 0.
    - Trip 1, HEAD: NEEDBITS(16) reads the magic 0x8b1f; the check becomes the CRC-32 of the two bytes, the reader
      is re-initialised and the trip ends in FLAGS ([arm_HEAD_gz_ok]).  Without the magic both models go to BAD.
    - Trip 2, FLAGS: the flags (CM 8, FLG 0) are read, then TIME / OS / EXLEN / EXTRA / NAME / COMMENT / HCRC fall
      through with no optional field, and HCRC resets the check to the CRC-32 start; the trip ends in TYPE
      ([arm_FLAGS_gz_ok]). *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZlibSpec.zmodel.InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZlibSpec.zmodel.InflateArms.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.ZlibSpec.zmodel.InflateArmsU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Spec.PngModel.Base.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Spec.PngModel.ZBitsIn.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.Spec.PngModel.Inflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Spec.PngModel.Checksum.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.BridgeM.IRelArr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeM.IRelInfl.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeM.IFuelInfl.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeM.IRelInfl14.   (* [14] *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.BridgeM.S5IFields.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeW.Infl.IInv.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeW.Infl.IBits.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeW.Infl.IArmHeadKit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeW.Infl.IArmTypeKit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeW.Infl.IGzKit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.ZlibSpec.zmodel.InflateArmsU.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

(** The fields of an updated state, call or register record, by [cbn].  [autorewrite] with the lemmas of [S5IFields]
    gives the same goal, but goes through all clauses of the relation once for each lemma. *)
Local Ltac fields_cbn :=
  cbn [ubsan_halts.ZlibSpec.zmodel.InflateState.is_mode ubsan_halts.ZlibSpec.zmodel.InflateState.is_last
    ubsan_halts.ZlibSpec.zmodel.InflateState.is_wrap ubsan_halts.ZlibSpec.zmodel.InflateState.is_havedict
    ubsan_halts.ZlibSpec.zmodel.InflateState.is_flags ubsan_halts.ZlibSpec.zmodel.InflateState.is_dmax
    ubsan_halts.ZlibSpec.zmodel.InflateState.is_check ubsan_halts.ZlibSpec.zmodel.InflateState.is_total
    ubsan_halts.ZlibSpec.zmodel.InflateState.is_head
       ubsan_halts.ZlibSpec.zmodel.InflateState.is_wbits ubsan_halts.ZlibSpec.zmodel.InflateState.is_wsize
         ubsan_halts.ZlibSpec.zmodel.InflateState.is_whave ubsan_halts.ZlibSpec.zmodel.InflateState.is_wnext
         ubsan_halts.ZlibSpec.zmodel.InflateState.is_window ubsan_halts.ZlibSpec.zmodel.InflateState.is_window_blk
         ubsan_halts.ZlibSpec.zmodel.InflateState.is_hold ubsan_halts.ZlibSpec.zmodel.InflateState.is_bits
       ubsan_halts.ZlibSpec.zmodel.InflateState.is_length ubsan_halts.ZlibSpec.zmodel.InflateState.is_offset
         ubsan_halts.ZlibSpec.zmodel.InflateState.is_extra ubsan_halts.ZlibSpec.zmodel.InflateState.is_lencode
         ubsan_halts.ZlibSpec.zmodel.InflateState.is_distcode ubsan_halts.ZlibSpec.zmodel.InflateState.is_lenbits
         ubsan_halts.ZlibSpec.zmodel.InflateState.is_distbits ubsan_halts.ZlibSpec.zmodel.InflateState.is_ncode
       ubsan_halts.ZlibSpec.zmodel.InflateState.is_nlen ubsan_halts.ZlibSpec.zmodel.InflateState.is_ndist
         ubsan_halts.ZlibSpec.zmodel.InflateState.is_have ubsan_halts.ZlibSpec.zmodel.InflateState.is_next
         ubsan_halts.ZlibSpec.zmodel.InflateState.is_lens ubsan_halts.ZlibSpec.zmodel.InflateState.is_work
         ubsan_halts.ZlibSpec.zmodel.InflateState.is_codes ubsan_halts.ZlibSpec.zmodel.InflateState.is_sane
         ubsan_halts.ZlibSpec.zmodel.InflateState.is_back
       ubsan_halts.ZlibSpec.zmodel.InflateState.is_was ubsan_halts.ZlibSpec.zmodel.InflateState.is_self_blk
         ubsan_halts.ZlibSpec.zmodel.InflateState.iset_mode ubsan_halts.ZlibSpec.zmodel.InflateState.iset_check
         ubsan_halts.ZlibSpec.zmodel.InflateState.iset_total ubsan_halts.ZlibSpec.zmodel.InflateState.iset_flags
         ubsan_halts.ZlibSpec.zmodel.InflateState.iset_length ubsan_halts.ZlibSpec.zmodel.InflateState.iset_wbits
       ubsan_halts.ZlibSpec.zmodel.InflateState.ic_input ubsan_halts.ZlibSpec.zmodel.InflateState.ic_next_in
         ubsan_halts.ZlibSpec.zmodel.InflateState.ic_avail_in ubsan_halts.ZlibSpec.zmodel.InflateState.ic_outbuf
         ubsan_halts.ZlibSpec.zmodel.InflateState.ic_next_out ubsan_halts.ZlibSpec.zmodel.InflateState.ic_avail_out
         ubsan_halts.ZlibSpec.zmodel.InflateState.ic_total_in
       ubsan_halts.ZlibSpec.zmodel.InflateState.ic_total_out ubsan_halts.ZlibSpec.zmodel.InflateState.ic_adler
         ubsan_halts.ZlibSpec.zmodel.InflateState.ic_data_type ubsan_halts.ZlibSpec.zmodel.InflateState.ic_msg
         ubsan_halts.ZlibSpec.zmodel.InflateState.icset_adler ubsan_halts.ZlibSpec.zmodel.InflateState.icset_total_out
       ubsan_halts.ZlibSpec.zmodel.InflateState.ir_next ubsan_halts.ZlibSpec.zmodel.InflateState.ir_have
         ubsan_halts.ZlibSpec.zmodel.InflateState.ir_put ubsan_halts.ZlibSpec.zmodel.InflateState.ir_left
         ubsan_halts.ZlibSpec.zmodel.InflateState.ir_hold ubsan_halts.ZlibSpec.zmodel.InflateState.ir_bits
         ubsan_halts.ZlibSpec.zmodel.InflateState.ir_in ubsan_halts.ZlibSpec.zmodel.InflateState.ir_out
         ubsan_halts.ZlibSpec.zmodel.InflateState.ir_ret
       ubsan_halts.ZlibSpec.zmodel.InflateState.irset_bits ubsan_halts.ZlibSpec.zmodel.InflateState.irset_hold
         ubsan_halts.ZlibSpec.zmodel.InflateState.irset_out ubsan_halts.ZlibSpec.zmodel.InflateState.irset_ret].

(** [is_flags] of an updated state: all that the flag tests below read *)
#[local] Create Rewrite HintDb gz_flags.
#[local] Hint Rewrite S5IFields.is_flags__iset_length S5IFields.is_flags__iset_mode S5IFields.is_flags__iset_flags
  : gz_flags.
(* I3a stage 3 (pc-inflate           ): a guard, so that a slow tactic names its line (600, the fleet's raised value) *)

(* I3a stage 3 (pc-inflate           ): also auto-detect (wrap 7) on a stream that opens with the magic; wrap 6 and 7
   read alike here (nonzero, the gzip bit set), and at 7 the magic's other branch cannot happen. *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Lemma arm_HEAD_gz_ok : forall c w q,
  ctx_rel FL c -> inv w q -> UB.Spec.PngModel.Inflate.q_mode q = UB.Spec.PngModel.Inflate.M_HEAD ->
  (ubsan_halts.ZlibSpec.zmodel.InflateState.is_wrap (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w) = 6
   \/ (ubsan_halts.ZlibSpec.zmodel.InflateState.is_wrap (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w) = 7
       /\ arr_get (ubsan_halts.ZlibSpec.zmodel.InflateState.ic_input (ubsan_halts.ZlibSpec.zmodel.InflateState.w_c w))
         (ubsan_halts.ZlibSpec.zmodel.InflateState.ir_next (ubsan_halts.ZlibSpec.zmodel.InflateState.w_r w)) = 31
       /\ arr_get (ubsan_halts.ZlibSpec.zmodel.InflateState.ic_input (ubsan_halts.ZlibSpec.zmodel.InflateState.w_c w))
         (ubsan_halts.ZlibSpec.zmodel.InflateState.ir_next (ubsan_halts.ZlibSpec.zmodel.InflateState.w_r w) + 1) = 139))
         ->
  step_ok (InflateArmsU.arm_HEAD ubsan_halts.ZlibSpec.zmodel.InflateState.ivar_ref w)
    (UB.Spec.PngModel.Inflate14.inf_HEAD14 c q).   (* [14] *)
Proof.
  intros c w q _ [Hc Hmd] Hm Hw67.
  unfold imode in Hmd. rewrite Hm in Hmd. cbv zeta in Hmd.
  assert (HG : ubsan_halts.ZlibSpec.zmodel.InflateState.ir_bits (ubsan_halts.ZlibSpec.zmodel.InflateState.w_r w) = 0 /\
    ubsan_halts.ZlibSpec.zmodel.InflateState.is_flags (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w) = -1
               /\ arr_get (ubsan_halts.ZlibSpec.zmodel.InflateState.ic_input
                 (ubsan_halts.ZlibSpec.zmodel.InflateState.w_c w)) (ubsan_halts.ZlibSpec.zmodel.InflateState.ir_next
                 (ubsan_halts.ZlibSpec.zmodel.InflateState.w_r w) + 2) = 8
               /\ arr_get (ubsan_halts.ZlibSpec.zmodel.InflateState.ic_input
                 (ubsan_halts.ZlibSpec.zmodel.InflateState.w_c w)) (ubsan_halts.ZlibSpec.zmodel.InflateState.ir_next
                 (ubsan_halts.ZlibSpec.zmodel.InflateState.w_r w) + 3) = 0).
  { destruct Hw67 as [H6 | (H7 & M0 & M1)]; [exact (proj1 (proj2 Hmd) H6)|].
    destruct (proj2 (proj2 Hmd) H7) as (B0 & F1 & HM). exact (conj B0 (conj F1 (HM M0 M1))). }
  destruct HG as (Hbt0 & Hfl1 & Hi2 & Hi3).
  assert (HW0 : (ubsan_halts.ZlibSpec.zmodel.InflateState.is_wrap (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w) =? 0)
    = false)
    by (destruct Hw67 as [E | (E & _)]; rewrite E; reflexivity).
  assert (HW2 : negb (Z.land (ubsan_halts.ZlibSpec.zmodel.InflateState.is_wrap
    (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w)) 2 =? 0) = true)
    by (destruct Hw67 as [E | (E & _)]; rewrite E; reflexivity).
  pose proof (icore_brel _ _ Hc) as Hb.
  destruct (icore_hd _ _ Hc) as (Hret & Hwr & _ & Hwb & _ & Hswb).
  pose proof Hb as (Hh0 & Hbb0 & Hn0 & _ & Hnn0 & _ & _ & _ & Hhr0 & Hin0).
  assert (Hrb0 : ZBitsIn.br_bits (UB.Spec.PngModel.Inflate.q_br q) = 0) by (rewrite <- Hbb0; exact Hbt0).
  unfold UB.Spec.PngModel.Inflate14.inf_HEAD14. cbv zeta. rewrite Hwr, HW0. cbv beta iota.   (* [14] *)
  destruct (UB.Spec.PngModel.Inflate.inf_nb 16 (UB.Spec.PngModel.Inflate.q_br q)) as [b|b] eqn:Hnb;
    [| cbn [step_ok UB.Spec.PngModel.Inflate.q_ret UB.Spec.PngModel.Inflate.qset_br]; rewrite Hret; intros H; exfalso;
      exact (ok_ne_end H)].
  destruct (needbits_sim w (UB.Spec.PngModel.Inflate.q_br q) b 16 Hb ltac:(lia) Hnb) as (E1 & Hb1 & H16 & Hin1 & Hsum1).
  destruct (nb16_0 _ _ Hrb0 Hnb) as (Hnx & Hbt16 & Hho1).
  destruct w as [s cw r]. cbn [ubsan_halts.ZlibSpec.zmodel.InflateState.w_s ubsan_halts.ZlibSpec.zmodel.InflateState.w_c
    ubsan_halts.ZlibSpec.zmodel.InflateState.w_r] in *.
  rewrite wbr_mkW in E1, Hb1.
  unfold InflateArmsU.arm_HEAD. s5run. rewrite HW0. cbv beta iota.
  rewrite (abind_ARun _ _ _ _ _ E1). cbv beta.
  rewrite (abind_ARun _ _ _ _ _ (hold_sim _ _ Hb1)). cbv beta.
  rewrite HW2. cbn [andb]. clear HW0 HW2.
  destruct (ZBitsIn.br_hold b =? 35615) eqn:Hmg.
  2:{ destruct Hw67 as [H6 | (H7 & M0 & M1)].
      - rewrite H6. change (Z.land 6 1 =? 0) with true. cbn [orb].
        cbn [step_ok]. intros H. exfalso. apply H. reflexivity.
      - exfalso.
        assert (Hrh0 : ZBitsIn.br_hold (UB.Spec.PngModel.Inflate.q_br q) = 0).
        { rewrite <- Hh0. rewrite Hbt0, Z.pow_0_r in Hhr0. lia. }
        assert (Hc0 : ZBitsIn.br_in (UB.Spec.PngModel.Inflate.q_br q) (ZBitsIn.br_next (UB.Spec.PngModel.Inflate.q_br
          q)) = 31).
        { rewrite <- Hn0, <- (proj1 (Hin0 _ Hnn0)). exact M0. }
        assert (Hc1 : ZBitsIn.br_in (UB.Spec.PngModel.Inflate.q_br q) (ZBitsIn.br_next (UB.Spec.PngModel.Inflate.q_br q)
          + 1) = 139).
        { rewrite <- Hn0, <- (proj1 (Hin0 (ubsan_halts.ZlibSpec.zmodel.InflateState.ir_next r + 1) ltac:(lia))). exact
          M1. }
        rewrite Hho1, Hrh0, Hc0, Hc1 in Hmg. vm_compute in Hmg. discriminate Hmg. }
  apply Z.eqb_eq in Hmg.
  (* I3a: wbits 0 (windowBits 16 / 32) becomes 15 on both sides; any other window is kept *)
  rewrite Hwb. destruct (ubsan_halts.ZlibSpec.zmodel.InflateState.is_wbits s =? 0) eqn:Ewb0; cbv iota.
  all: s5run; rewrite ?Ewb0; cbv beta iota.
  all: s5run; unfold ubsan_halts.ZlibSpec.zmodel.InflateArms.CRC2; s5run.
  all: cbn [ubsan_halts.ZlibSpec.zmodel.InflateState.abind ubsan_halts.ZlibSpec.zmodel.InflateState.aret
    ubsan_halts.ZlibSpec.zmodel.InflateState.gs ubsan_halts.ZlibSpec.zmodel.InflateState.gr
    ubsan_halts.ZlibSpec.zmodel.InflateState.us ubsan_halts.ZlibSpec.zmodel.InflateState.uc
    ubsan_halts.ZlibSpec.zmodel.InflateState.ur ubsan_halts.ZlibSpec.zmodel.InflateArms.set_mode].
  all: autorewrite with s5w; rewrite ?wbr_s, ?wbr_c, ?wbr_r.
  all: cbn [step_ok]; intros _; eexists; split; [reflexivity|].
  all: apply inv_eta; autorewrite with s5w; rewrite ?wbr_s, ?wbr_c, ?wbr_r; cbn
    [ubsan_halts.ZlibSpec.zmodel.InflateState.w_s ubsan_halts.ZlibSpec.zmodel.InflateState.w_c
    ubsan_halts.ZlibSpec.zmodel.InflateState.w_r].
  all: split;
    [ (* icore after the magic *)
      pose proof Hb1 as Hb1'; destruct (brel_rng _ _ Hb1') as (Hbr2 & Hhr2 & Hn2 & Hv2 & Hnv2);
      unfold icore, iw_rel, ist_core_rel, hdr_rel, win_rel, cur_rel, tab_rel, bld_rel, zstrm_rel in Hc |- *;
      cbv zeta in Hc |- *; cbn [ubsan_halts.ZlibSpec.zmodel.InflateState.w_s
        ubsan_halts.ZlibSpec.zmodel.InflateState.w_c ubsan_halts.ZlibSpec.zmodel.InflateState.w_r] in Hc |- *;
      repeat match goal with H : _ /\ _ |- _ => destruct H end;
      fields_cbn; setbr_cbn; rt_cbn;
      cbn [UB.Spec.PngModel.Inflate.set_wbits UB.Spec.PngModel.Inflate.s_win UB.Spec.PngModel.Inflate.w_wbits
        UB.Spec.PngModel.Inflate.w_wsize UB.Spec.PngModel.Inflate.w_whave UB.Spec.PngModel.Inflate.w_wnext
        UB.Spec.PngModel.Inflate.w_alloc UB.Spec.PngModel.Inflate.w_win
                              UB.Spec.PngModel.Inflate.s_hdr UB.Spec.PngModel.Inflate.s_cur
                                UB.Spec.PngModel.Inflate.s_tab UB.Spec.PngModel.Inflate.s_bld
                                UB.Spec.PngModel.Inflate.s_hold UB.Spec.PngModel.Inflate.s_bits];
      rewrite ?Hin1; conjs;
      (* I3a stage 3: the frame clauses first, and lia last on a context without the wrap's clauses *)
      try solve [ assumption | reflexivity
                | (rewrite Hmg; exact crc_magic)
                | (intros _ [?Hw5 | [?Hw7 ?Hf0]]; exfalso;
                   [destruct Hw67 as [? | (? & _)]; congruence | congruence])
                | (intros _; split; [assumption | intros Hf; exfalso; exact (Hf Hfl1)])
                | (intros Hg'; split;
                   [ match goal with H : _ -> ubsan_halts.ZlibSpec.zmodel.InflateState.is_head _ = 0 /\ _ |- _ => exact
                     (proj1 (H Hg')) end
                   | intros Hf; exfalso; exact (Hf Hfl1) ])
                | (match goal with Hi : _ <> None <-> UB.Spec.PngModel.Inflate.w_alloc _ = true, Hn :
                  ubsan_halts.ZlibSpec.zmodel.InflateState.is_window_blk _ = None |- _ =>
                     intros Ha; exfalso; exact (proj2 Hi Ha Hn) end)
                | (clear_wrapcl; lia)
                | (rewrite Z.pow_0_r; clear_wrapcl; lia)
                | (unfold wb_rng; clear_wrapcl; lia) ]
    | (* FLAGS: the accumulator is empty, and the next two input bytes are CM 8 and FLG 0 *)
      unfold imode; rt_cbn; cbn [ubsan_halts.ZlibSpec.zmodel.InflateState.w_s
        ubsan_halts.ZlibSpec.zmodel.InflateState.w_c ubsan_halts.ZlibSpec.zmodel.InflateState.w_r];
      autorewrite with s5i_mode s5i_check s5i_wbits s5ir_bits s5ir_hold; setbr_cbn;
      rewrite Hnx, <- Hn0;
      split; [reflexivity|];
      split; [destruct Hw67 as [E | (E & _)]; [left; exact E | right; split; [exact E | rewrite Hfl1; discriminate]]|];
      split; [exact Hi2 | rewrite <- Z.add_assoc; exact Hi3] ].
Qed.

(* ------------------------------------------------------------------------- *)
(* Trip 2: FLAGS falls through to TYPE                                       *)
(* ------------------------------------------------------------------------- *)

(** The flag tests of minigzip's FLG 0 header (flags 8), both models. *)
End RtBudS.
Ltac fold_flags :=
  repeat match goal with
  | |- context [Z.land 8 ?k =? ?z] =>
      let v := eval vm_compute in (Z.land 8 k =? z) in
      lazymatch v with
      | true => change (Z.land 8 k =? z) with true
      | false => change (Z.land 8 k =? z) with false
      end
  end; cbn [negb andb orb].
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

End RtBudS.
Ltac s5go := repeat (first [ progress s5run | progress (cbv iota) ]).
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

End RtBudS.
Ltac rt_cbn2 :=
  rt_cbn; cbn [UB.Spec.PngModel.Inflate.set_length UB.Spec.PngModel.Inflate.s_hdr UB.Spec.PngModel.Inflate.s_win
    UB.Spec.PngModel.Inflate.s_cur UB.Spec.PngModel.Inflate.s_tab UB.Spec.PngModel.Inflate.s_bld
    UB.Spec.PngModel.Inflate.u_length UB.Spec.PngModel.Inflate.u_offset UB.Spec.PngModel.Inflate.u_extra
               UB.Spec.PngModel.Inflate.u_back UB.Spec.PngModel.Inflate.u_was UB.Spec.PngModel.Inflate.t_codes
                 UB.Spec.PngModel.Inflate.w_win].
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

End RtBudS.
Ltac leave_ok Hret :=
  cbn [step_ok]; rt_cbn2; rewrite Hret; intros ?H; exfalso; exact (ok_ne_end H).
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Lemma arm_FLAGS_gz_ok : forall c w q,
  ctx_rel FL c -> inv w q -> UB.Spec.PngModel.Inflate.q_mode q = UB.Spec.PngModel.Inflate.M_FLAGS ->
  step_ok (InflateArmsU.arm_FLAGS w) (UB.Spec.PngModel.Inflate.inf_FLAGS q).
Proof.
  intros c w q _ [Hc Hmd] Hm.
  unfold imode in Hmd. rewrite Hm in Hmd. cbv zeta in Hmd. destruct Hmd as (Hbt0 & Hw6 & Hi0 & Hi1).
  pose proof (icore_brel _ _ Hc) as Hb.
  destruct (icore_hd _ _ Hc) as (Hret & Hwr & _).
  destruct (icore_flags _ _ Hc) as [_ Hg]. destruct (Hg Hw6) as [Hhd0 _]. clear Hg.
  pose proof Hb as (Hh0 & Hbb0 & Hn0 & _ & Hnn0 & _ & _ & _ & Hhr0 & Hin0).
  assert (Hrb0 : ZBitsIn.br_bits (UB.Spec.PngModel.Inflate.q_br q) = 0) by (rewrite <- Hbb0; exact Hbt0).
  assert (Hrh0 : ZBitsIn.br_hold (UB.Spec.PngModel.Inflate.q_br q) = 0).
  { rewrite <- Hh0. rewrite Hbt0, Z.pow_0_r in Hhr0. lia. }
  assert (Hc0 : ZBitsIn.br_in (UB.Spec.PngModel.Inflate.q_br q) (ZBitsIn.br_next (UB.Spec.PngModel.Inflate.q_br q)) =
    8).
  { rewrite <- Hn0, <- (proj1 (Hin0 _ Hnn0)). exact Hi0. }
  assert (Hc1 : ZBitsIn.br_in (UB.Spec.PngModel.Inflate.q_br q) (ZBitsIn.br_next (UB.Spec.PngModel.Inflate.q_br q) + 1)
    = 0).
  { rewrite <- Hn0, <- (proj1 (Hin0 (ubsan_halts.ZlibSpec.zmodel.InflateState.ir_next
    (ubsan_halts.ZlibSpec.zmodel.InflateState.w_r w) + 1) ltac:(lia))). exact Hi1. }
  destruct w as [s cw r]. cbn [ubsan_halts.ZlibSpec.zmodel.InflateState.w_s ubsan_halts.ZlibSpec.zmodel.InflateState.w_c
    ubsan_halts.ZlibSpec.zmodel.InflateState.w_r] in *.
  (* FLAGS: NEEDBITS(16) reads CM 8 and FLG 0 *)
  unfold UB.Spec.PngModel.Inflate.inf_FLAGS.
  destruct (UB.Spec.PngModel.Inflate.inf_nb 16 (UB.Spec.PngModel.Inflate.q_br q)) as [b|b] eqn:Hnb; [| leave_ok Hret].
  remember (ZBitsIn.br_initbits b) as bi eqn:Ebi.
  destruct (needbits_sim (ubsan_halts.ZlibSpec.zmodel.InflateState.mkW s cw r) (UB.Spec.PngModel.Inflate.q_br q) b 16 Hb
    ltac:(lia) Hnb) as (_ & Hb1 & _ & Hin1 & Hsum1).
  rewrite wbr_mkW in Hb1.
  destruct (nb16_0 _ _ Hrb0 Hnb) as (_ & _ & Hho1).
  assert (Hhb : ZBitsIn.br_hold b = 8) by (rewrite Hho1, Hrh0, Hc0, Hc1; reflexivity).
  cbv zeta. rt_cbn2. rewrite Hhb, Hwr. fold_flags. cbv iota.
  unfold InflateArmsU.arm_FLAGS.
  rewrite (ab_nb _ _ _ _ _ 16 Hb ltac:(lia) Hnb).
  s5run. rewrite hold_setbr, Hhb. replace (swrap32 8) with 8 by reflexivity.
  autorewrite with s5i_flags. fold_flags. s5go.
  unfold ubsan_halts.ZlibSpec.zmodel.InflateArms.hcrc_on. autorewrite with s5i_flags. fold_flags. s5go.
  rewrite initbits_setbr, <- Ebi.
  pose proof (brel_init _ s _ _ _ Hb1) as Hbi. rewrite <- Ebi in Hbi.
  (* TIME: NEEDBITS(32) reads MTIME *)
  unfold UB.Spec.PngModel.Inflate.inf_TIME. cbv zeta. rt_cbn2.
  destruct (UB.Spec.PngModel.Inflate.inf_nb 32 bi) as [b2|b2] eqn:Hnb2; [| leave_ok Hret].
  remember (ZBitsIn.br_initbits b2) as bi2 eqn:Ebi2.
  destruct (needbits_sim _ bi b2 32 Hbi ltac:(lia) Hnb2) as (_ & Hb2 & _ & Hin2 & Hsum2).
  rewrite wbr_mkW, setbr_setbr in Hb2.
  fold_flags. cbv iota.
  unfold InflateArmsU.arm_TIME.
  rewrite (ab_nb _ _ _ _ _ 32 Hbi ltac:(lia) Hnb2). rewrite setbr_setbr.
  s5run. unfold ubsan_halts.ZlibSpec.zmodel.InflateArms.hcrc_on. autorewrite with gz_flags. fold_flags. s5go.
  rewrite initbits_setbr, <- Ebi2.
  pose proof (brel_init _ s _ _ _ Hb2) as Hbi2. rewrite <- Ebi2 in Hbi2.
  (* OS: NEEDBITS(16) reads XFL and OS *)
  unfold UB.Spec.PngModel.Inflate.inf_OS. cbv zeta. rt_cbn2.
  destruct (UB.Spec.PngModel.Inflate.inf_nb 16 bi2) as [b3|b3] eqn:Hnb3; [| leave_ok Hret].
  remember (ZBitsIn.br_initbits b3) as bi3 eqn:Ebi3.
  destruct (needbits_sim _ bi2 b3 16 Hbi2 ltac:(lia) Hnb3) as (_ & Hb3 & _ & Hin3 & Hsum3).
  rewrite wbr_mkW, setbr_setbr in Hb3.
  fold_flags. cbv iota.
  unfold InflateArmsU.arm_OS.
  rewrite (ab_nb _ _ _ _ _ 16 Hbi2 ltac:(lia) Hnb3). rewrite setbr_setbr.
  s5run. unfold ubsan_halts.ZlibSpec.zmodel.InflateArms.hcrc_on. autorewrite with gz_flags. fold_flags. s5go.
  rewrite initbits_setbr, <- Ebi3.
  (* EXLEN, EXTRA, NAME, COMMENT: FLG 0, no optional field *)
  unfold UB.Spec.PngModel.Inflate.inf_EXLEN. cbv zeta. rt_cbn2. fold_flags. cbv iota.
  unfold InflateArmsU.arm_EXLEN. s5go. autorewrite with gz_flags. fold_flags. s5go.
  unfold UB.Spec.PngModel.Inflate.inf_EXTRA. cbv zeta. rt_cbn2. fold_flags. cbv iota.
  unfold InflateArmsU.arm_EXTRA. s5go. autorewrite with gz_flags. fold_flags. s5go.
  unfold UB.Spec.PngModel.Inflate.inf_NAME. cbv zeta. rt_cbn2. fold_flags. cbv iota.
  unfold InflateArmsU.arm_NAME, InflateArmsU.name_like. s5go. autorewrite with gz_flags. fold_flags. s5go.
  unfold UB.Spec.PngModel.Inflate.inf_COMMENT. cbv zeta. rt_cbn2. fold_flags. cbv iota.
  unfold InflateArmsU.arm_COMMENT, InflateArmsU.name_like. s5go. autorewrite with gz_flags. fold_flags. s5go.
  (* HCRC: no header CRC; the check restarts at CRC-32's start, mode TYPE *)
  unfold UB.Spec.PngModel.Inflate.inf_HCRC. cbv zeta. rt_cbn2. fold_flags. cbv iota.
  unfold InflateArmsU.arm_HCRC. s5go. autorewrite with gz_flags. fold_flags. s5go.
  cbn [ubsan_halts.ZlibSpec.zmodel.InflateState.abind ubsan_halts.ZlibSpec.zmodel.InflateState.aret
    ubsan_halts.ZlibSpec.zmodel.InflateState.gs ubsan_halts.ZlibSpec.zmodel.InflateState.gr
    ubsan_halts.ZlibSpec.zmodel.InflateState.us ubsan_halts.ZlibSpec.zmodel.InflateState.uc
    ubsan_halts.ZlibSpec.zmodel.InflateState.ur ubsan_halts.ZlibSpec.zmodel.InflateArms.set_mode].
  autorewrite with s5w.
  cbn [step_ok]. intros _. eexists. split; [reflexivity|].
  apply inv_eta. autorewrite with s5w. cbn [ubsan_halts.ZlibSpec.zmodel.InflateState.w_s
    ubsan_halts.ZlibSpec.zmodel.InflateState.w_c ubsan_halts.ZlibSpec.zmodel.InflateState.w_r].
  subst bi bi2 bi3.
  cbn [ZBitsIn.br_initbits ZBitsIn.br_in ZBitsIn.br_next ZBitsIn.br_have] in Hin2, Hin3, Hsum2, Hsum3.
  destruct (brel_rng _ _ Hb3) as (Hbr3 & Hhr3 & Hn3 & Hv3 & Hnv3).
  assert (Hin4 : ZBitsIn.br_in b3 = ZBitsIn.br_in (UB.Spec.PngModel.Inflate.q_br q)) by congruence.
  assert (Hsum4 : ZBitsIn.br_next b3 + ZBitsIn.br_have b3 = ZBitsIn.br_next (UB.Spec.PngModel.Inflate.q_br q) +
    ZBitsIn.br_have (UB.Spec.PngModel.Inflate.q_br q)) by lia.
  split.
  - unfold icore, iw_rel, ist_core_rel, hdr_rel, win_rel, cur_rel, tab_rel, bld_rel, zstrm_rel in Hc |- *.
    cbv zeta in Hc |- *. cbn [ubsan_halts.ZlibSpec.zmodel.InflateState.w_s ubsan_halts.ZlibSpec.zmodel.InflateState.w_c
      ubsan_halts.ZlibSpec.zmodel.InflateState.w_r] in Hc |- *.
    repeat match goal with H : _ /\ _ |- _ => destruct H end.
    fields_cbn. setbr_cbn; rt_cbn2. rewrite ?Hin4. conjs.
    all: try solve [ assumption | reflexivity | exact crc_init
                   | (intros _ [?Hw5 | [?Hw7 ?Hf0]]; exfalso;
                      [destruct Hw6 as [? | (? & _)]; congruence | congruence])
                   | (intros _; split; [exact Hhd0 | intros _; split; reflexivity])
                   | (clear_wrapcl; lia)
                   | (rewrite Z.pow_0_r; clear_wrapcl; lia) ].
  - unfold imode. rt_cbn2. exact I.
Qed.

End RtBudS.
