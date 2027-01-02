(** * BridgeM.Infl.IArmGz — the gzip header, both trips (       , 2026-11-03, R2 B1).

    minigzip's stream is gzip (inflateInit2 at windowBits 31: wrap 6) with a 10-byte header and FLG 0.
    - Trip 1, HEAD: NEEDBITS(16) reads the magic 0x8b1f; the check becomes the CRC-32 of the two bytes, the reader
      is re-initialised and the trip ends in FLAGS ([arm_HEAD_gz_ok]).  Without the magic both models go to BAD.
    - Trip 2, FLAGS: the flags (CM 8, FLG 0) are read, then TIME / OS / EXLEN / EXTRA / NAME / COMMENT / HCRC fall
      through with no optional field, and HCRC resets the check to the CRC-32 start; the trip ends in TYPE
      ([arm_FLAGS_gz_ok]). *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require InflateState InflateArms.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec.PngModel Require Base ZBitsIn Inflate Checksum.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.BridgeM Require Import IRelArr IRelInfl IFuelInfl.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.BridgeM Require S5IFields.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.BridgeM.Infl Require Import IInv IBits IArmHeadKit IArmTypeKit IGzKit.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

Lemma arm_HEAD_gz_ok : forall c w q,
  ctx_rel FL c -> inv w q -> RI.q_mode q = RI.M_HEAD -> IS.is_wrap (IS.w_s w) = 6 ->
  step_ok (IA.arm_HEAD IS.ivar_ref w) (RI.inf_HEAD c q).
Proof.
  intros c w q _ [Hc Hmd] Hm Hw6.
  unfold imode in Hmd. rewrite Hm in Hmd. cbv zeta in Hmd. destruct (Hmd Hw6) as (Hbt0 & Hfl1 & Hi2 & Hi3).
  pose proof (icore_brel _ _ Hc) as Hb.
  destruct (icore_hd _ _ Hc) as (Hret & Hwr & _ & Hwb & _ & Hswb).
  pose proof Hb as (Hh0 & Hbb0 & Hn0 & _).
  assert (Hrb0 : RB.br_bits (RI.q_br q) = 0) by (rewrite <- Hbb0; exact Hbt0).
  unfold RI.inf_HEAD. cbv zeta. rewrite Hwr, Hw6. change (6 =? 0) with false. cbv beta iota.
  destruct (RI.inf_nb 16 (RI.q_br q)) as [b|b] eqn:Hnb;
    [| cbn [step_ok RI.q_ret RI.qset_br]; rewrite Hret; intros H; exfalso; exact (ok_ne_end H)].
  destruct (needbits_sim w (RI.q_br q) b 16 Hb ltac:(lia) Hnb) as (E1 & Hb1 & H16 & Hin1 & Hsum1).
  destruct (nb16_0 _ _ Hrb0 Hnb) as (Hnx & Hbt16 & _).
  destruct w as [s cw r]. cbn [IS.w_s IS.w_c IS.w_r] in *.
  rewrite wbr_mkW in E1, Hb1.
  unfold IA.arm_HEAD. s5run. rewrite Hw6. change (6 =? 0) with false. cbv beta iota.
  rewrite (abind_ARun _ _ _ _ _ E1). cbv beta.
  rewrite (abind_ARun _ _ _ _ _ (hold_sim _ _ Hb1)). cbv beta.
  change (negb (Z.land 6 2 =? 0)) with true. cbn [andb].
  destruct (RB.br_hold b =? 35615) eqn:Hmg.
  2:{ change (Z.land 6 1 =? 0) with true. cbn [orb].
      cbn [step_ok]. intros H. exfalso. apply H. reflexivity. }
  apply Z.eqb_eq in Hmg.
  rewrite Hwb. change (15 =? 0) with false. cbv iota.
  s5run. rewrite Hswb. change (15 =? 0) with false. cbv beta iota.
  s5run. unfold IA.CRC2. s5run.
  cbn [IS.abind IS.aret IS.gs IS.gr IS.us IS.uc IS.ur IA.set_mode].
  autorewrite with s5w. rewrite ?wbr_s, ?wbr_c, ?wbr_r.
  cbn [step_ok]. intros _. eexists. split; [reflexivity|].
  apply inv_eta. autorewrite with s5w. rewrite ?wbr_s, ?wbr_c, ?wbr_r. cbn [IS.w_s IS.w_c IS.w_r].
  split.
  - (* icore after the magic *)
    pose proof Hb1 as Hb1'. destruct (brel_rng _ _ Hb1') as (Hbr2 & Hhr2 & Hn2 & Hv2 & Hnv2).
    unfold icore, iw_rel, ist_core_rel, hdr_rel, win_rel, cur_rel, tab_rel, bld_rel, zstrm_rel in Hc |- *.
    cbv zeta in Hc |- *. cbn [IS.w_s IS.w_c IS.w_r] in Hc |- *.
    repeat match goal with H : _ /\ _ |- _ => destruct H end.
    autorewrite with s5i_mode s5i_check s5ir_bits s5ir_hold.
    setbr_cbn; rt_cbn. rewrite ?Hin1. conjs.
    all: try solve [ assumption | reflexivity | lia
                   | (rewrite Hmg; exact crc_magic)
                   | (intros _ ?Hw5; exfalso; congruence)
                   | (intros _; split; [assumption | intros Hf; exfalso; exact (Hf Hfl1)])
                   | (rewrite Z.pow_0_r; lia) ].
  - (* FLAGS: the accumulator is empty, and the next two input bytes are CM 8 and FLG 0 *)
    unfold imode. rt_cbn. cbn [IS.w_s IS.w_c IS.w_r].
    autorewrite with s5i_mode s5i_check s5ir_bits s5ir_hold. setbr_cbn.
    rewrite Hnx, <- Hn0.
    split; [reflexivity|]. split; [exact Hw6|].
    split; [exact Hi2 | rewrite <- Z.add_assoc; exact Hi3].
Qed.

(* ------------------------------------------------------------------------- *)
(* Trip 2: FLAGS falls through to TYPE                                       *)
(* ------------------------------------------------------------------------- *)

(** The flag tests of minigzip's FLG 0 header (flags 8), both models. *)
Ltac fold_flags :=
  repeat match goal with
  | |- context [Z.land 8 ?k =? ?z] =>
      let v := eval vm_compute in (Z.land 8 k =? z) in
      lazymatch v with
      | true => change (Z.land 8 k =? z) with true
      | false => change (Z.land 8 k =? z) with false
      end
  end; cbn [negb andb orb].

Ltac s5go := repeat (first [ progress s5run | progress (cbv iota) ]).

Ltac rt_cbn2 :=
  rt_cbn; cbn [RI.set_length RI.s_hdr RI.s_win RI.s_cur RI.s_tab RI.s_bld RI.u_length RI.u_offset RI.u_extra
               RI.u_back RI.u_was RI.t_codes RI.w_win].

Ltac leave_ok Hret :=
  cbn [step_ok]; rt_cbn2; rewrite Hret; intros ?H; exfalso; exact (ok_ne_end H).

Lemma arm_FLAGS_gz_ok : forall c w q,
  ctx_rel FL c -> inv w q -> RI.q_mode q = RI.M_FLAGS ->
  step_ok (IA.arm_FLAGS w) (RI.inf_FLAGS q).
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
  cbv zeta. rt_cbn2. rewrite Hhb, Hwr, Hw6. fold_flags. cbv iota.
  unfold IA.arm_FLAGS.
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
  unfold IA.arm_TIME.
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
  unfold IA.arm_OS.
  rewrite (ab_nb _ _ _ _ _ 16 Hbi2 ltac:(lia) Hnb3). rewrite setbr_setbr.
  s5run. unfold IA.hcrc_on. autorewrite with s5i_mode s5i_flags. fold_flags. s5go.
  rewrite initbits_setbr, <- Ebi3.
  (* EXLEN, EXTRA, NAME, COMMENT: FLG 0, no optional field *)
  unfold RI.inf_EXLEN. cbv zeta. rt_cbn2. fold_flags. cbv iota.
  unfold IA.arm_EXLEN. s5go. autorewrite with s5i_mode s5i_flags. fold_flags. s5go.
  unfold RI.inf_EXTRA. cbv zeta. rt_cbn2. fold_flags. cbv iota.
  unfold IA.arm_EXTRA. s5go. autorewrite with s5i_mode s5i_flags. fold_flags. s5go.
  unfold RI.inf_NAME. cbv zeta. rt_cbn2. fold_flags. cbv iota.
  unfold IA.arm_NAME, IA.name_like. s5go. autorewrite with s5i_mode s5i_flags s5i_length. fold_flags. s5go.
  unfold RI.inf_COMMENT. cbv zeta. rt_cbn2. fold_flags. cbv iota.
  unfold IA.arm_COMMENT, IA.name_like. s5go. autorewrite with s5i_mode s5i_flags s5i_length. fold_flags. s5go.
  (* HCRC: no header CRC; the check restarts at CRC-32's start, mode TYPE *)
  unfold RI.inf_HCRC. cbv zeta. rt_cbn2. fold_flags. cbv iota.
  unfold IA.arm_HCRC. s5go. autorewrite with s5i_mode s5i_flags s5i_length. fold_flags. s5go.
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
    all: try solve [ assumption | reflexivity | lia | exact crc_init
                   | (intros _ ?Hw5; exfalso; congruence)
                   | (intros _; split; [exact Hhd0 | intros _; split; reflexivity])
                   | (rewrite Z.pow_0_r; lia) ].
  - unfold imode. rt_cbn2. exact I.
Qed.
