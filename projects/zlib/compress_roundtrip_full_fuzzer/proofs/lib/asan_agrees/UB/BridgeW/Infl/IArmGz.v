(*                           (round B of the 1.4 top, TrArms road (A)): rt14 REPLACE; arm_HEAD_gz_ok is stated at
   RT's 1.4 HEAD (RI14.inf_HEAD14); its gzip branch is RT's text, so the walk is unchanged.  Edits marked [14]. *)
(* U twin of                       (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(* P4 merged UB world (pc-inflate           ,                     ): live references to the other side's twins re-pointed. *)
(* BridgeW twin of                       (md5                                 ), pc-inflate           , I3a; module paths only *)
(** * BridgeM.Infl.IArmGz — the gzip header, both trips (       ,           , R2 B1).

    minigzip's stream is gzip (inflateInit2 at windowBits 31: wrap 6) with a 10-byte header and FLG 0.
    - Trip 1, HEAD: NEEDBITS(16) reads the magic 0x8b1f; the check becomes the CRC-32 of the two bytes, the reader
      is re-initialised and the trip ends in FLAGS ([arm_HEAD_gz_ok]).  Without the magic both models go to BAD.
    - Trip 2, FLAGS: the flags (CM 8, FLG 0) are read, then TIME / OS / EXLEN / EXTRA / NAME / COMMENT / HCRC fall
      through with no optional field, and HCRC resets the check to the CRC-32 start; the trip ends in TYPE
      ([arm_FLAGS_gz_ok]). *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZlibSpec.zmodel Require InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZlibSpec.zmodel Require InflateArms.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.PngModel Require Base.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.PngModel Require ZBitsIn.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.Spec.PngModel.Inflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.PngModel Require Checksum.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.BridgeM Require Import IRelArr.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.BridgeM.IRelInfl.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.BridgeM.IFuelInfl.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.BridgeM.IRelInfl14.   (* [14] *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.BridgeM Require S5IFields.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.BridgeW.Infl.IInv.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.BridgeW.Infl.IBits.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.BridgeW.Infl.IArmHeadKit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.BridgeW.Infl.IArmTypeKit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.BridgeW.Infl.IGzKit.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.
(* kitfix4 alias stage: Module IAU := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateArmsU expanded *)
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.
(* I3a stage 3 (pc-inflate           ): a guard, so that a slow tactic names its line (600, the fleet's raised value) *)

(* I3a stage 3 (pc-inflate           ): also auto-detect (wrap 7) on a stream that opens with the magic; wrap 6 and 7
   read alike here (nonzero, the gzip bit set), and at 7 the magic's other branch cannot happen. *)
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Lemma arm_HEAD_gz_ok : forall c w q,
  ctx_rel FL c -> inv w q -> RI.q_mode q = RI.M_HEAD ->
  (IS.is_wrap (IS.w_s w) = 6
   \/ (IS.is_wrap (IS.w_s w) = 7
       /\ arr_get (IS.ic_input (IS.w_c w)) (IS.ir_next (IS.w_r w)) = 31
       /\ arr_get (IS.ic_input (IS.w_c w)) (IS.ir_next (IS.w_r w) + 1) = 139)) ->
  step_ok (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.arm_HEAD IS.ivar_ref w) (RI14.inf_HEAD14 c q).   (* [14] *)
Proof.
  intros c w q _ [Hc Hmd] Hm Hw67.
  unfold imode in Hmd. rewrite Hm in Hmd. cbv zeta in Hmd.
  assert (HG : IS.ir_bits (IS.w_r w) = 0 /\ IS.is_flags (IS.w_s w) = -1
               /\ arr_get (IS.ic_input (IS.w_c w)) (IS.ir_next (IS.w_r w) + 2) = 8
               /\ arr_get (IS.ic_input (IS.w_c w)) (IS.ir_next (IS.w_r w) + 3) = 0).
  { destruct Hw67 as [H6 | (H7 & M0 & M1)]; [exact (proj1 (proj2 Hmd) H6)|].
    destruct (proj2 (proj2 Hmd) H7) as (B0 & F1 & HM). exact (conj B0 (conj F1 (HM M0 M1))). }
  destruct HG as (Hbt0 & Hfl1 & Hi2 & Hi3).
  assert (HW0 : (IS.is_wrap (IS.w_s w) =? 0) = false)
    by (destruct Hw67 as [E | (E & _)]; rewrite E; reflexivity).
  assert (HW2 : negb (Z.land (IS.is_wrap (IS.w_s w)) 2 =? 0) = true)
    by (destruct Hw67 as [E | (E & _)]; rewrite E; reflexivity).
  pose proof (icore_brel _ _ Hc) as Hb.
  destruct (icore_hd _ _ Hc) as (Hret & Hwr & _ & Hwb & _ & Hswb).
  pose proof Hb as (Hh0 & Hbb0 & Hn0 & _ & Hnn0 & _ & _ & _ & Hhr0 & Hin0).
  assert (Hrb0 : RB.br_bits (RI.q_br q) = 0) by (rewrite <- Hbb0; exact Hbt0).
  unfold RI14.inf_HEAD14. cbv zeta. rewrite Hwr, HW0. cbv beta iota.   (* [14] *)
  destruct (RI.inf_nb 16 (RI.q_br q)) as [b|b] eqn:Hnb;
    [| cbn [step_ok RI.q_ret RI.qset_br]; rewrite Hret; intros H; exfalso; exact (ok_ne_end H)].
  destruct (needbits_sim w (RI.q_br q) b 16 Hb ltac:(lia) Hnb) as (E1 & Hb1 & H16 & Hin1 & Hsum1).
  destruct (nb16_0 _ _ Hrb0 Hnb) as (Hnx & Hbt16 & Hho1).
  destruct w as [s cw r]. cbn [IS.w_s IS.w_c IS.w_r] in *.
  rewrite wbr_mkW in E1, Hb1.
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.arm_HEAD. s5run. rewrite HW0. cbv beta iota.
  rewrite (abind_ARun _ _ _ _ _ E1). cbv beta.
  rewrite (abind_ARun _ _ _ _ _ (hold_sim _ _ Hb1)). cbv beta.
  rewrite HW2. cbn [andb]. clear HW0 HW2.
  destruct (RB.br_hold b =? 35615) eqn:Hmg.
  2:{ destruct Hw67 as [H6 | (H7 & M0 & M1)].
      - rewrite H6. change (Z.land 6 1 =? 0) with true. cbn [orb].
        cbn [step_ok]. intros H. exfalso. apply H. reflexivity.
      - exfalso.
        assert (Hrh0 : RB.br_hold (RI.q_br q) = 0).
        { rewrite <- Hh0. rewrite Hbt0, Z.pow_0_r in Hhr0. lia. }
        assert (Hc0 : RB.br_in (RI.q_br q) (RB.br_next (RI.q_br q)) = 31).
        { rewrite <- Hn0, <- (proj1 (Hin0 _ Hnn0)). exact M0. }
        assert (Hc1 : RB.br_in (RI.q_br q) (RB.br_next (RI.q_br q) + 1) = 139).
        { rewrite <- Hn0, <- (proj1 (Hin0 (IS.ir_next r + 1) ltac:(lia))). exact M1. }
        rewrite Hho1, Hrh0, Hc0, Hc1 in Hmg. vm_compute in Hmg. discriminate Hmg. }
  apply Z.eqb_eq in Hmg.
  (* I3a: wbits 0 (windowBits 16 / 32) becomes 15 on both sides; any other window is kept *)
  rewrite Hwb. destruct (IS.is_wbits s =? 0) eqn:Ewb0; cbv iota.
  all: s5run; rewrite ?Ewb0; cbv beta iota.
  all: s5run; unfold IA.CRC2; s5run.
  all: cbn [IS.abind IS.aret IS.gs IS.gr IS.us IS.uc IS.ur IA.set_mode].
  all: autorewrite with s5w; rewrite ?wbr_s, ?wbr_c, ?wbr_r.
  all: cbn [step_ok]; intros _; eexists; split; [reflexivity|].
  all: apply inv_eta; autorewrite with s5w; rewrite ?wbr_s, ?wbr_c, ?wbr_r; cbn [IS.w_s IS.w_c IS.w_r].
  all: split;
    [ (* icore after the magic *)
      pose proof Hb1 as Hb1'; destruct (brel_rng _ _ Hb1') as (Hbr2 & Hhr2 & Hn2 & Hv2 & Hnv2);
      unfold icore, iw_rel, ist_core_rel, hdr_rel, win_rel, cur_rel, tab_rel, bld_rel, zstrm_rel in Hc |- *;
      cbv zeta in Hc |- *; cbn [IS.w_s IS.w_c IS.w_r] in Hc |- *;
      repeat match goal with H : _ /\ _ |- _ => destruct H end;
      autorewrite with s5i_mode s5i_check s5i_wbits s5ir_bits s5ir_hold;
      setbr_cbn; rt_cbn; cbn [RI.set_wbits RI.s_win RI.w_wbits RI.w_wsize RI.w_whave RI.w_wnext RI.w_alloc RI.w_win
                              RI.s_hdr RI.s_cur RI.s_tab RI.s_bld RI.s_hold RI.s_bits];
      rewrite ?Hin1; conjs;
      (* I3a stage 3: the frame clauses first, and lia last on a context without the wrap's clauses *)
      try solve [ assumption | reflexivity
                | (rewrite Hmg; exact crc_magic)
                | (intros _ [?Hw5 | [?Hw7 ?Hf0]]; exfalso;
                   [destruct Hw67 as [? | (? & _)]; congruence | congruence])
                | (intros _; split; [assumption | intros Hf; exfalso; exact (Hf Hfl1)])
                | (intros Hg'; split;
                   [ match goal with H : _ -> IS.is_head _ = 0 /\ _ |- _ => exact (proj1 (H Hg')) end
                   | intros Hf; exfalso; exact (Hf Hfl1) ])
                | (match goal with Hi : _ <> None <-> RI.w_alloc _ = true, Hn : IS.is_window_blk _ = None |- _ =>
                     intros Ha; exfalso; exact (proj2 Hi Ha Hn) end)
                | (clear_wrapcl; lia)
                | (rewrite Z.pow_0_r; clear_wrapcl; lia)
                | (unfold wb_rng; clear_wrapcl; lia) ]
    | (* FLAGS: the accumulator is empty, and the next two input bytes are CM 8 and FLG 0 *)
      unfold imode; rt_cbn; cbn [IS.w_s IS.w_c IS.w_r];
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
  rt_cbn; cbn [RI.set_length RI.s_hdr RI.s_win RI.s_cur RI.s_tab RI.s_bld RI.u_length RI.u_offset RI.u_extra
               RI.u_back RI.u_was RI.t_codes RI.w_win].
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
  ctx_rel FL c -> inv w q -> RI.q_mode q = RI.M_FLAGS ->
  step_ok (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.arm_FLAGS w) (RI.inf_FLAGS q).
Proof.
  intros c w q _ [Hc Hmd] Hm.
  unfold imode in Hmd. rewrite Hm in Hmd. cbv zeta in Hmd. destruct Hmd as (Hbt0 & Hw6 & Hi0 & Hi1).
  pose proof (icore_brel _ _ Hc) as Hb.
  destruct (icore_hd _ _ Hc) as (Hret & Hwr & _).
  destruct (icore_flags _ _ Hc) as [_ Hg]. destruct (Hg Hw6) as [Hhd0 _]. clear Hg.
  pose proof Hb as (Hh0 & Hbb0 & Hn0 & _ & Hnn0 & _ & _ & _ & Hhr0 & Hin0).
  assert (Hrb0 : RB.br_bits (RI.q_br q) = 0) by (rewrite <- Hbb0; exact Hbt0).
  assert (Hrh0 : RB.br_hold (RI.q_br q) = 0).
  { rewrite <- Hh0. rewrite Hbt0, Z.pow_0_r in Hhr0. lia. }
  assert (Hc0 : RB.br_in (RI.q_br q) (RB.br_next (RI.q_br q)) = 8).
  { rewrite <- Hn0, <- (proj1 (Hin0 _ Hnn0)). exact Hi0. }
  assert (Hc1 : RB.br_in (RI.q_br q) (RB.br_next (RI.q_br q) + 1) = 0).
  { rewrite <- Hn0, <- (proj1 (Hin0 (IS.ir_next (IS.w_r w) + 1) ltac:(lia))). exact Hi1. }
  destruct w as [s cw r]. cbn [IS.w_s IS.w_c IS.w_r] in *.
  (* FLAGS: NEEDBITS(16) reads CM 8 and FLG 0 *)
  unfold RI.inf_FLAGS.
  destruct (RI.inf_nb 16 (RI.q_br q)) as [b|b] eqn:Hnb; [| leave_ok Hret].
  remember (RB.br_initbits b) as bi eqn:Ebi.
  destruct (needbits_sim (IS.mkW s cw r) (RI.q_br q) b 16 Hb ltac:(lia) Hnb) as (_ & Hb1 & _ & Hin1 & Hsum1).
  rewrite wbr_mkW in Hb1.
  destruct (nb16_0 _ _ Hrb0 Hnb) as (_ & _ & Hho1).
  assert (Hhb : RB.br_hold b = 8) by (rewrite Hho1, Hrh0, Hc0, Hc1; reflexivity).
  cbv zeta. rt_cbn2. rewrite Hhb, Hwr. fold_flags. cbv iota.
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.arm_FLAGS.
  rewrite (ab_nb _ _ _ _ _ 16 Hb ltac:(lia) Hnb).
  s5run. rewrite hold_setbr, Hhb. replace (swrap32 8) with 8 by reflexivity.
  autorewrite with s5i_flags. fold_flags. s5go.
  unfold IA.hcrc_on. autorewrite with s5i_flags. fold_flags. s5go.
  rewrite initbits_setbr, <- Ebi.
  pose proof (brel_init _ s _ _ _ Hb1) as Hbi. rewrite <- Ebi in Hbi.
  (* TIME: NEEDBITS(32) reads MTIME *)
  unfold RI.inf_TIME. cbv zeta. rt_cbn2.
  destruct (RI.inf_nb 32 bi) as [b2|b2] eqn:Hnb2; [| leave_ok Hret].
  remember (RB.br_initbits b2) as bi2 eqn:Ebi2.
  destruct (needbits_sim _ bi b2 32 Hbi ltac:(lia) Hnb2) as (_ & Hb2 & _ & Hin2 & Hsum2).
  rewrite wbr_mkW, setbr_setbr in Hb2.
  fold_flags. cbv iota.
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.arm_TIME.
  rewrite (ab_nb _ _ _ _ _ 32 Hbi ltac:(lia) Hnb2). rewrite setbr_setbr.
  s5run. unfold IA.hcrc_on. autorewrite with s5i_mode s5i_flags. fold_flags. s5go.
  rewrite initbits_setbr, <- Ebi2.
  pose proof (brel_init _ s _ _ _ Hb2) as Hbi2. rewrite <- Ebi2 in Hbi2.
  (* OS: NEEDBITS(16) reads XFL and OS *)
  unfold RI.inf_OS. cbv zeta. rt_cbn2.
  destruct (RI.inf_nb 16 bi2) as [b3|b3] eqn:Hnb3; [| leave_ok Hret].
  remember (RB.br_initbits b3) as bi3 eqn:Ebi3.
  destruct (needbits_sim _ bi2 b3 16 Hbi2 ltac:(lia) Hnb3) as (_ & Hb3 & _ & Hin3 & Hsum3).
  rewrite wbr_mkW, setbr_setbr in Hb3.
  fold_flags. cbv iota.
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.arm_OS.
  rewrite (ab_nb _ _ _ _ _ 16 Hbi2 ltac:(lia) Hnb3). rewrite setbr_setbr.
  s5run. unfold IA.hcrc_on. autorewrite with s5i_mode s5i_flags. fold_flags. s5go.
  rewrite initbits_setbr, <- Ebi3.
  (* EXLEN, EXTRA, NAME, COMMENT: FLG 0, no optional field *)
  unfold RI.inf_EXLEN. cbv zeta. rt_cbn2. fold_flags. cbv iota.
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.arm_EXLEN. s5go. autorewrite with s5i_mode s5i_flags. fold_flags. s5go.
  unfold RI.inf_EXTRA. cbv zeta. rt_cbn2. fold_flags. cbv iota.
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.arm_EXTRA. s5go. autorewrite with s5i_mode s5i_flags. fold_flags. s5go.
  unfold RI.inf_NAME. cbv zeta. rt_cbn2. fold_flags. cbv iota.
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.arm_NAME, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.name_like. s5go. autorewrite with s5i_mode s5i_flags s5i_length. fold_flags. s5go.
  unfold RI.inf_COMMENT. cbv zeta. rt_cbn2. fold_flags. cbv iota.
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.arm_COMMENT, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.name_like. s5go. autorewrite with s5i_mode s5i_flags s5i_length. fold_flags. s5go.
  (* HCRC: no header CRC; the check restarts at CRC-32's start, mode TYPE *)
  unfold RI.inf_HCRC. cbv zeta. rt_cbn2. fold_flags. cbv iota.
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.arm_HCRC. s5go. autorewrite with s5i_mode s5i_flags s5i_length. fold_flags. s5go.
  cbn [IS.abind IS.aret IS.gs IS.gr IS.us IS.uc IS.ur IA.set_mode].
  autorewrite with s5w.
  cbn [step_ok]. intros _. eexists. split; [reflexivity|].
  apply inv_eta. autorewrite with s5w. cbn [IS.w_s IS.w_c IS.w_r].
  subst bi bi2 bi3.
  cbn [RB.br_initbits RB.br_in RB.br_next RB.br_have] in Hin2, Hin3, Hsum2, Hsum3.
  destruct (brel_rng _ _ Hb3) as (Hbr3 & Hhr3 & Hn3 & Hv3 & Hnv3).
  assert (Hin4 : RB.br_in b3 = RB.br_in (RI.q_br q)) by congruence.
  assert (Hsum4 : RB.br_next b3 + RB.br_have b3 = RB.br_next (RI.q_br q) + RB.br_have (RI.q_br q)) by lia.
  split.
  - unfold icore, iw_rel, ist_core_rel, hdr_rel, win_rel, cur_rel, tab_rel, bld_rel, zstrm_rel in Hc |- *.
    cbv zeta in Hc |- *. cbn [IS.w_s IS.w_c IS.w_r] in Hc |- *.
    repeat match goal with H : _ /\ _ |- _ => destruct H end.
    autorewrite with s5i_mode s5i_check s5i_flags s5i_length s5ic_adler s5ir_bits s5ir_hold.
    setbr_cbn; rt_cbn2. rewrite ?Hin4. conjs.
    all: try solve [ assumption | reflexivity | exact crc_init
                   | (intros _ [?Hw5 | [?Hw7 ?Hf0]]; exfalso;
                      [destruct Hw6 as [? | (? & _)]; congruence | congruence])
                   | (intros _; split; [exact Hhd0 | intros _; split; reflexivity])
                   | (clear_wrapcl; lia)
                   | (rewrite Z.pow_0_r; clear_wrapcl; lia) ].
  - unfold imode. rt_cbn2. exact I.
Qed.

End RtBudS.
