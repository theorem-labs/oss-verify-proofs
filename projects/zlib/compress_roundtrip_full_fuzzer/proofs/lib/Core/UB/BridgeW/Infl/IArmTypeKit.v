(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* U twin of                            (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(* P4 merged UB world (pc-inflate           ,                     ): live references to the other side's twins re-pointed. *)
(* BridgeW twin of                            (md5                                 ), pc-inflate           , I3a; module paths only *)
(** * Bridge.Infl.IArmTypeKit — the shared kit of pairs I7 (TYPE, TYPEDO) and I8 (STORED,
    COPY_, COPY).

    [icore] carried across each move these arms make:
    - a bit-reader move: S5's [wbr w b'] against RT's [qset_br q b'] ([icore_wbr]), and the
      [IBits] macro equations restated against an [icore] hypothesis ([icore_needbits],
      [icore_dropbits], [icore_bytebits], [icore_initbits], [icore_bits], [icore_hold]);
    - a state write: S5's [iset_mode]/[iset_last]/[iset_length]/[fixedtables] against RT's
      [qmode]/[set_last]/[set_length]/[fixedtables] ([icore_mode], [icore_last],
      [icore_length], [icore_fixed]), all through [icore_st];
    - the per-trip outcomes ([step_leave_ok], [step_bad_ok], [step_cont_ok]) and the [imode]
      cases these arms end in. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZlibSpec.zmodel.InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZlibSpec.zmodel.InflateArms.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.ZlibSpec.zmodel.InflateArmsU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Spec.PngModel.Base.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Spec.PngModel.ZBitsIn.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.Spec.PngModel.Inflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.BridgeM.IRelArr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeM.IRelInfl.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.BridgeM.S5IFields.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeW.Infl.IInv.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeW.Infl.IBits.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.ZlibSpec.zmodel.InflateArmsU.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

(** Split conjunctions (never [<->]), closing each piece by an assumption when one fits. *)
Ltac csplit := repeat (first [assumption | match goal with |- _ /\ _ => split end]).

(** Reduce S5's monad up to the next macro (a stuck [abind] is left folded), and step over
    a macro with its equation [E : macro w = ARun v w']. *)
Ltac s5red := cbn [ubsan_halts.ZlibSpec.zmodel.InflateState.abind ubsan_halts.ZlibSpec.zmodel.InflateState.gs
  ubsan_halts.ZlibSpec.zmodel.InflateState.gr ubsan_halts.ZlibSpec.zmodel.InflateState.us
  ubsan_halts.ZlibSpec.zmodel.InflateState.uc ubsan_halts.ZlibSpec.zmodel.InflateState.ur
  ubsan_halts.ZlibSpec.zmodel.InflateState.aret ubsan_halts.ZlibSpec.zmodel.InflateState.aleave
  ubsan_halts.ZlibSpec.zmodel.InflateArms.set_mode].
Ltac s5step E := rewrite (abind_ARun _ _ _ _ _ E); s5red.

(** The flush tests both models make, at [FL = Z_NO_FLUSH]. *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Lemma fl_trees_s5 : (ubsan_halts.ZlibSpec.zmodel.InflateState.iv_flush_exits
  ubsan_halts.ZlibSpec.zmodel.InflateState.ivar_ref && (FL =? Z_TREES)) = false.
Proof. reflexivity. Qed.
Lemma fl_trees_rt : (FL =? UB.Spec.PngModel.Inflate.Z_TREES) = false.
Proof. reflexivity. Qed.
Lemma fl_type_s5 : (ubsan_halts.ZlibSpec.zmodel.InflateState.iv_flush_exits
  ubsan_halts.ZlibSpec.zmodel.InflateState.ivar_ref && ((FL =? Z_BLOCK) || (FL =? Z_TREES))) = false.
Proof. reflexivity. Qed.
Lemma fl_type_rt : ((FL =? Base.Z_BLOCK) || (FL =? UB.Spec.PngModel.Inflate.Z_TREES)) = false.
Proof. reflexivity. Qed.

(** S5's [wrap32] and RT's [u32] agree on all of [Z]. *)
Lemma wrap32_u32 : forall x, wrap32 x = Base.u32 x.
Proof. intros x. rewrite wrap32_mod. reflexivity. Qed.

End RtBudS.
Ltac icore_destr H :=
  unfold icore, iw_rel in H; cbv zeta in H;
  destruct H as ((?Hcore & ?Hh & ?Hbt & ?Hn & ?Hv & ?Hn0 & ?Hv0 & ?Hlen & ?Hinr & ?Hput & ?Hleft
                  & ?Hp0 & ?Hl0 & ?Hol & ?Hor & ?Hz & ?Hi & ?Ho & ?Hr)
                 & ?Hret & ?Hbr & ?Hhr & ?H8 & ?Hin & ?Hot & ?Hpl & ?Hnv & ?Hout & ?Htot & ?Hstot
                 & ?Hwrap & ?Hwb & ?Hhd & ?Hsane & ?Hws & ?Hwh & ?Hwn & ?Hwin & ?Hfl & ?Hcodes & ?Hwbyte & ?Hobyte).
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

(* ------------------------------------------------------------------------- *)
(* Reading icore                                                             *)
(* ------------------------------------------------------------------------- *)

Lemma icore_core : forall w q, icore w q -> ist_core_rel (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w)
  (UB.Spec.PngModel.Inflate.q_st q).
Proof. intros w q H. icore_destr H. exact Hcore. Qed.

Lemma icore_ret : forall w q, icore w q -> UB.Spec.PngModel.Inflate.q_ret q = Base.Z_OK.
Proof. intros w q H. icore_destr H. exact Hret. Qed.

Lemma icore_b8 : forall w q, icore w q -> ZBitsIn.br_bits (UB.Spec.PngModel.Inflate.q_br q) <= 8 * ZBitsIn.br_next
  (UB.Spec.PngModel.Inflate.q_br q).
Proof. intros w q H. icore_destr H. rewrite <- Hbt, <- Hn. exact H8. Qed.

Lemma icore_next0 : forall w q, icore w q -> 0 <= ZBitsIn.br_next (UB.Spec.PngModel.Inflate.q_br q).
Proof. intros w q H. icore_destr H. rewrite <- Hn. exact Hn0. Qed.

Lemma icore_flags : forall w q, icore w q -> fclause (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w).
Proof. intros w q H. icore_destr H. exact Hfl. Qed.

(**         (R2 B1): [m_val] is FLAGS only at M_FLAGS. *)
Lemma mval_flags : forall m, UB.Spec.PngModel.Inflate.m_val m = ubsan_halts.ZlibSpec.zmodel.InflateState.FLAGS -> m =
  UB.Spec.PngModel.Inflate.M_FLAGS.
Proof. intros m. destruct m; vm_compute; intros E; first [reflexivity | discriminate E]. Qed.

Lemma icore_codes : forall w q, icore w q -> forall i, code_rng (UB.Spec.PngModel.Inflate.t_codes
  (UB.Spec.PngModel.Inflate.s_tab (UB.Spec.PngModel.Inflate.q_st q)) i).
Proof. intros w q H. icore_destr H. exact Hcodes. Qed.

Lemma icore_mode_eq : forall w q, icore w q -> ubsan_halts.ZlibSpec.zmodel.InflateState.is_mode
  (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w) = UB.Spec.PngModel.Inflate.m_val (UB.Spec.PngModel.Inflate.q_mode q).
Proof. intros w q H. exact (proj1 (proj1 (icore_core w q H))). Qed.

Lemma icore_last_eq : forall w q, icore w q ->
  ubsan_halts.ZlibSpec.zmodel.InflateState.is_last (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w) =
    UB.Spec.PngModel.Inflate.h_last (UB.Spec.PngModel.Inflate.s_hdr (UB.Spec.PngModel.Inflate.q_st q)).
Proof. intros w q H. exact (proj1 (proj2 (proj1 (icore_core w q H)))). Qed.

Lemma icore_length_eq : forall w q, icore w q ->
  ubsan_halts.ZlibSpec.zmodel.InflateState.is_length (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w) =
    UB.Spec.PngModel.Inflate.u_length (UB.Spec.PngModel.Inflate.s_cur (UB.Spec.PngModel.Inflate.q_st q)).
Proof. intros w q H. exact (proj1 (proj1 (proj2 (proj2 (icore_core w q H))))). Qed.

Lemma icore_mode_nh : forall w q, icore w q -> UB.Spec.PngModel.Inflate.q_mode q <> UB.Spec.PngModel.Inflate.M_HEAD ->
  ubsan_halts.ZlibSpec.zmodel.InflateState.is_mode (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w) <>
    ubsan_halts.ZlibSpec.zmodel.InflateState.HEAD.
Proof.
  intros w q H Hq E. apply Hq. apply UB.Spec.PngModel.Inflate.m_val_inj.
  rewrite <- (icore_mode_eq w q H). exact E.
Qed.

(* ------------------------------------------------------------------------- *)
(* Outcomes and modes                                                        *)
(* ------------------------------------------------------------------------- *)

Lemma ok_ne_end : Base.Z_OK <> Base.Z_STREAM_END.
Proof. unfold Base.Z_OK, Base.Z_STREAM_END. discriminate. Qed.

Lemma step_leave_ok : forall sr q, UB.Spec.PngModel.Inflate.q_ret q = Base.Z_OK -> step_ok sr
  (UB.Spec.PngModel.Inflate.InfLeave q).
Proof. intros sr q H. unfold step_ok. intros E. rewrite H in E. exfalso. exact (ok_ne_end E). Qed.

Lemma step_bad_ok : forall sr q, UB.Spec.PngModel.Inflate.q_mode q = UB.Spec.PngModel.Inflate.M_BAD -> step_ok sr
  (UB.Spec.PngModel.Inflate.InfCont q).
Proof. intros sr q H. unfold step_ok. intros E. contradiction. Qed.

Lemma step_cont_ok : forall w' q', inv w' q' -> step_ok (ubsan_halts.ZlibSpec.zmodel.InflateState.ARun tt w')
  (UB.Spec.PngModel.Inflate.InfCont q').
Proof. intros w' q' H. unfold step_ok. intros _. exists w'. split; [reflexivity | exact H]. Qed.

Lemma imode_check : forall w q, UB.Spec.PngModel.Inflate.q_mode q = UB.Spec.PngModel.Inflate.M_CHECK -> imode w q.
Proof. intros w q E. unfold imode. rewrite E. exact I. Qed.
Lemma imode_stored : forall w q, UB.Spec.PngModel.Inflate.q_mode q = UB.Spec.PngModel.Inflate.M_STORED -> imode w q.
Proof. intros w q E. unfold imode. rewrite E. exact I. Qed.
Lemma imode_table : forall w q, UB.Spec.PngModel.Inflate.q_mode q = UB.Spec.PngModel.Inflate.M_TABLE -> imode w q.
Proof. intros w q E. unfold imode. rewrite E. exact I. Qed.
Lemma imode_type : forall w q, UB.Spec.PngModel.Inflate.q_mode q = UB.Spec.PngModel.Inflate.M_TYPE -> imode w q.
Proof. intros w q E. unfold imode. rewrite E. exact I. Qed.
Lemma imode_len_ : forall w q, UB.Spec.PngModel.Inflate.q_mode q = UB.Spec.PngModel.Inflate.M_LEN_ -> tviews_blk w q ->
  imode w q.
Proof. intros w q E H. unfold imode. rewrite E. exact H. Qed.
Lemma imode_copy : forall w q, UB.Spec.PngModel.Inflate.q_mode q = UB.Spec.PngModel.Inflate.M_COPY ->
  0 <= ubsan_halts.ZlibSpec.zmodel.InflateState.is_length (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w) < 65536 ->
    imode w q.
Proof. intros w q E H. unfold imode. rewrite E. exact H. Qed.
Lemma imode_copy_ : forall w q, UB.Spec.PngModel.Inflate.q_mode q = UB.Spec.PngModel.Inflate.M_COPY_ ->
  0 <= ubsan_halts.ZlibSpec.zmodel.InflateState.is_length (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w) < 65536 ->
    imode w q.
Proof. intros w q E H. unfold imode. rewrite E. exact H. Qed.

(* ------------------------------------------------------------------------- *)
(* Bit-reader moves                                                          *)
(* ------------------------------------------------------------------------- *)

Lemma brel_wset_s : forall w s b, brel w b -> brel (ubsan_halts.ZlibSpec.zmodel.InflateState.wset_s w s) b.
Proof. intros w s b H. unfold brel in *. cbv zeta in *. autorewrite with s5w. exact H. Qed.

Lemma icore_wbr : forall w q b',
  icore w q -> brel (wbr w b') b' ->
  ZBitsIn.br_in b' = ZBitsIn.br_in (UB.Spec.PngModel.Inflate.q_br q) ->
  ZBitsIn.br_next b' + ZBitsIn.br_have b' = ZBitsIn.br_next (UB.Spec.PngModel.Inflate.q_br q) + ZBitsIn.br_have
    (UB.Spec.PngModel.Inflate.q_br q) ->
  ZBitsIn.br_bits b' <= 8 * ZBitsIn.br_next b' ->
  icore (wbr w b') (UB.Spec.PngModel.Inflate.qset_br q b').
Proof.
  intros w q b' H Hb Hin' Hsum H8'.
  destruct Hb as (_ & _ & _ & _ & Hn0' & Hv0' & Hnv' & Hbt' & Hhr' & _).
  rewrite wbr_r in Hn0', Hv0', Hnv', Hbt', Hhr'.
  cbn [setbr ubsan_halts.ZlibSpec.zmodel.InflateState.ir_next ubsan_halts.ZlibSpec.zmodel.InflateState.ir_have
    ubsan_halts.ZlibSpec.zmodel.InflateState.ir_bits ubsan_halts.ZlibSpec.zmodel.InflateState.ir_hold] in Hn0', Hv0',
    Hnv', Hbt', Hhr'.
  icore_destr H.
  unfold icore, iw_rel. cbv zeta.
  rewrite wbr_s, wbr_c, wbr_r. setbr_cbn.
  cbn [UB.Spec.PngModel.Inflate.qset_br UB.Spec.PngModel.Inflate.q_st UB.Spec.PngModel.Inflate.q_z
    UB.Spec.PngModel.Inflate.q_br UB.Spec.PngModel.Inflate.q_ob UB.Spec.PngModel.Inflate.q_in
    UB.Spec.PngModel.Inflate.q_out UB.Spec.PngModel.Inflate.q_ret].
  rewrite Hin'.
  csplit; try reflexivity; lia.
Qed.

Lemma nb_go_inv : forall f n b b', UB.Spec.PngModel.Inflate.inf_nb_go f n b = UB.Spec.PngModel.Inflate.NBOk b' ->
  ZBitsIn.br_bits b' - 8 * ZBitsIn.br_next b' = ZBitsIn.br_bits b - 8 * ZBitsIn.br_next b.
Proof.
  induction f as [|f IH]; intros n b b' Hf; cbn [UB.Spec.PngModel.Inflate.inf_nb_go] in Hf.
  - destruct (ZBitsIn.br_bits b <? n); [discriminate|]. injection Hf as <-. reflexivity.
  - destruct (ZBitsIn.br_bits b <? n).
    + destruct (ZBitsIn.br_pullbyte b) as [b1|] eqn:Hp; [|discriminate].
      pose proof (ZBitsIn.br_pullbyte_step b b1 Hp) as (_ & Hn1 & Hb1 & _).
      rewrite (IH n b1 b' Hf). lia.
    + injection Hf as <-. reflexivity.
Qed.

Lemma icore_needbits : forall w q b b' n,
  icore w q -> UB.Spec.PngModel.Inflate.q_br q = b -> 0 <= n <= 32 -> UB.Spec.PngModel.Inflate.inf_nb n b =
    UB.Spec.PngModel.Inflate.NBOk b' ->
  InflateArmsU.NEEDBITS n w = ubsan_halts.ZlibSpec.zmodel.InflateState.ARun tt (wbr w b') /\ icore (wbr w b')
    (UB.Spec.PngModel.Inflate.qset_br q b') /\ n <= ZBitsIn.br_bits b'.
Proof.
  intros w q b b' n H Eb Hn Hf. subst b.
  destruct (needbits_sim w (UB.Spec.PngModel.Inflate.q_br q) b' n (icore_brel w q H) Hn Hf) as (E & Hb' & Hle & Hin &
    Hsum).
  split; [exact E|]. split; [|exact Hle].
  apply icore_wbr; [exact H | exact Hb' | exact Hin | exact Hsum |].
  pose proof (nb_go_inv _ _ _ _ Hf). pose proof (icore_b8 w q H). lia.
Qed.

Lemma icore_dropbits : forall w q b n,
  icore w q -> UB.Spec.PngModel.Inflate.q_br q = b -> 0 <= n <= ZBitsIn.br_bits b ->
  ubsan_halts.ZlibSpec.zmodel.InflateArms.DROPBITS n w = ubsan_halts.ZlibSpec.zmodel.InflateState.ARun tt (wbr w
    (ZBitsIn.br_dropbits n b))
  /\ icore (wbr w (ZBitsIn.br_dropbits n b)) (UB.Spec.PngModel.Inflate.qset_br q (ZBitsIn.br_dropbits n b)).
Proof.
  intros w q b n H Eb Hn. subst b.
  destruct (dropbits_sim w (UB.Spec.PngModel.Inflate.q_br q) n (icore_brel w q H) Hn) as (E & Hb').
  split; [exact E|].
  apply icore_wbr; [exact H | exact Hb' | reflexivity | reflexivity |].
  pose proof (icore_b8 w q H). cbn [ZBitsIn.br_bits ZBitsIn.br_next ZBitsIn.br_dropbits]. lia.
Qed.

Lemma icore_bytebits : forall w q b,
  icore w q -> UB.Spec.PngModel.Inflate.q_br q = b ->
  ubsan_halts.ZlibSpec.zmodel.InflateArms.BYTEBITS w = ubsan_halts.ZlibSpec.zmodel.InflateState.ARun tt (wbr w
    (ZBitsIn.br_bytebits b))
  /\ icore (wbr w (ZBitsIn.br_bytebits b)) (UB.Spec.PngModel.Inflate.qset_br q (ZBitsIn.br_bytebits b)).
Proof.
  intros w q b H Eb. subst b.
  destruct (bytebits_sim w (UB.Spec.PngModel.Inflate.q_br q) (icore_brel w q H)) as (E & Hb').
  split; [exact E|].
  apply icore_wbr; [exact H | exact Hb' | reflexivity | reflexivity |].
  pose proof (icore_b8 w q H).
  pose proof (icore_brel w q H) as (_ & Hbt & _ & _ & _ & _ & _ & Hbr & _). rewrite Hbt in Hbr.
  assert (0 <= Z.land (ZBitsIn.br_bits (UB.Spec.PngModel.Inflate.q_br q)) 7) by (apply Z.land_nonneg; right; lia).
  unfold ZBitsIn.br_bytebits. cbn [ZBitsIn.br_bits ZBitsIn.br_next ZBitsIn.br_dropbits]. lia.
Qed.

Lemma icore_initbits : forall w q b,
  icore w q -> UB.Spec.PngModel.Inflate.q_br q = b ->
  ubsan_halts.ZlibSpec.zmodel.InflateArms.INITBITS w = ubsan_halts.ZlibSpec.zmodel.InflateState.ARun tt (wbr w
    (ZBitsIn.br_initbits b))
  /\ icore (wbr w (ZBitsIn.br_initbits b)) (UB.Spec.PngModel.Inflate.qset_br q (ZBitsIn.br_initbits b)).
Proof.
  intros w q b H Eb. subst b.
  destruct (initbits_sim w (UB.Spec.PngModel.Inflate.q_br q) (icore_brel w q H)) as (E & Hb').
  split; [exact E|].
  apply icore_wbr; [exact H | exact Hb' | reflexivity | reflexivity |].
  pose proof (icore_next0 w q H). cbn [ZBitsIn.br_bits ZBitsIn.br_next ZBitsIn.br_initbits]. lia.
Qed.

Lemma icore_bits : forall w q b n, icore w q -> UB.Spec.PngModel.Inflate.q_br q = b -> 0 <= n <= 32 ->
  ubsan_halts.ZlibSpec.zmodel.InflateArms.BITS n w = ubsan_halts.ZlibSpec.zmodel.InflateState.ARun (ZBitsIn.br_bits_of n
    b) w.
Proof. intros w q b n H Eb Hn. subst b. exact (bits_sim w _ n (icore_brel w q H) Hn). Qed.

Lemma icore_hold : forall w q b, icore w q -> UB.Spec.PngModel.Inflate.q_br q = b ->
  ubsan_halts.ZlibSpec.zmodel.InflateArms.HOLD w = ubsan_halts.ZlibSpec.zmodel.InflateState.ARun (ZBitsIn.br_hold b) w.
Proof. intros w q b H Eb. subst b. exact (hold_sim w _ (icore_brel w q H)). Qed.

(* ------------------------------------------------------------------------- *)
(* State writes                                                              *)
(* ------------------------------------------------------------------------- *)

Lemma icore_st : forall w q s' st',
  icore w q -> ist_core_rel s' st' ->
  ubsan_halts.ZlibSpec.zmodel.InflateState.is_total s' = ubsan_halts.ZlibSpec.zmodel.InflateState.is_total
    (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w) -> ubsan_halts.ZlibSpec.zmodel.InflateState.is_wrap s' =
    ubsan_halts.ZlibSpec.zmodel.InflateState.is_wrap (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w) ->
  ubsan_halts.ZlibSpec.zmodel.InflateState.is_wbits s' = ubsan_halts.ZlibSpec.zmodel.InflateState.is_wbits
    (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w) -> ubsan_halts.ZlibSpec.zmodel.InflateState.is_havedict s' =
    ubsan_halts.ZlibSpec.zmodel.InflateState.is_havedict (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w) ->
  ubsan_halts.ZlibSpec.zmodel.InflateState.is_sane s' = ubsan_halts.ZlibSpec.zmodel.InflateState.is_sane
    (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w) -> ubsan_halts.ZlibSpec.zmodel.InflateState.is_wsize s' =
    ubsan_halts.ZlibSpec.zmodel.InflateState.is_wsize (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w) ->
  ubsan_halts.ZlibSpec.zmodel.InflateState.is_whave s' = ubsan_halts.ZlibSpec.zmodel.InflateState.is_whave
    (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w) -> ubsan_halts.ZlibSpec.zmodel.InflateState.is_wnext s' =
    ubsan_halts.ZlibSpec.zmodel.InflateState.is_wnext (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w) ->
  ubsan_halts.ZlibSpec.zmodel.InflateState.is_window_blk s' = ubsan_halts.ZlibSpec.zmodel.InflateState.is_window_blk
    (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w) ->
  UB.Spec.PngModel.Inflate.w_win (UB.Spec.PngModel.Inflate.s_win st') = UB.Spec.PngModel.Inflate.w_win
    (UB.Spec.PngModel.Inflate.s_win (UB.Spec.PngModel.Inflate.q_st q)) ->
  fclause s' ->
  (forall i, code_rng (UB.Spec.PngModel.Inflate.t_codes (UB.Spec.PngModel.Inflate.s_tab st') i)) ->
  icore (ubsan_halts.ZlibSpec.zmodel.InflateState.wset_s w s') (UB.Spec.PngModel.Inflate.qset_st q st').
Proof.
  intros w q s' st' H Hc E1 E2 E3 E4 E5 E6 E7 E8 E9 Ew Hf Hcd.
  destruct Hf as [Hf1 Hf2].
  icore_destr H.
  unfold icore, iw_rel. cbv zeta. autorewrite with s5w.
  cbn [UB.Spec.PngModel.Inflate.qset_st UB.Spec.PngModel.Inflate.q_st UB.Spec.PngModel.Inflate.q_z
    UB.Spec.PngModel.Inflate.q_br UB.Spec.PngModel.Inflate.q_ob UB.Spec.PngModel.Inflate.q_in
    UB.Spec.PngModel.Inflate.q_out UB.Spec.PngModel.Inflate.q_ret].
  rewrite E1, E2, E3, E4, E5, E6, E7, E8, E9, Ew.
  rewrite E2 in Hf1, Hf2.
  csplit.
Qed.

Lemma icr_mode : forall s st m,
  ist_core_rel s st -> ist_core_rel (ubsan_halts.ZlibSpec.zmodel.InflateState.iset_mode s
    (UB.Spec.PngModel.Inflate.m_val m)) (UB.Spec.PngModel.Inflate.set_mode st m).
Proof.
  intros s st m (Hh & Hw & Hc & Ht & Hb).
  unfold ist_core_rel. unfold hdr_rel, win_rel, cur_rel, tab_rel, bld_rel in *.
  autorewrite with s5i_mode.
  cbn [UB.Spec.PngModel.Inflate.set_mode UB.Spec.PngModel.Inflate.s_hdr UB.Spec.PngModel.Inflate.s_win
    UB.Spec.PngModel.Inflate.s_cur UB.Spec.PngModel.Inflate.s_tab UB.Spec.PngModel.Inflate.s_bld
    UB.Spec.PngModel.Inflate.h_mode UB.Spec.PngModel.Inflate.h_last UB.Spec.PngModel.Inflate.h_wrap
       UB.Spec.PngModel.Inflate.h_havedict UB.Spec.PngModel.Inflate.h_flags UB.Spec.PngModel.Inflate.h_dmax
         UB.Spec.PngModel.Inflate.h_check UB.Spec.PngModel.Inflate.h_total UB.Spec.PngModel.Inflate.h_head].
  destruct Hh as (_ & Hh).
  exact (conj (conj eq_refl Hh) (conj Hw (conj Hc (conj Ht Hb)))).
Qed.

Lemma icr_last : forall s st v,
  ist_core_rel s st -> ist_core_rel (ubsan_halts.ZlibSpec.zmodel.InflateState.iset_last s v)
    (UB.Spec.PngModel.Inflate.set_last st v).
Proof.
  intros s st v (Hh & Hw & Hc & Ht & Hb).
  unfold ist_core_rel. unfold hdr_rel, win_rel, cur_rel, tab_rel, bld_rel in *.
  autorewrite with s5i_last.
  cbn [UB.Spec.PngModel.Inflate.set_last UB.Spec.PngModel.Inflate.s_hdr UB.Spec.PngModel.Inflate.s_win
    UB.Spec.PngModel.Inflate.s_cur UB.Spec.PngModel.Inflate.s_tab UB.Spec.PngModel.Inflate.s_bld
    UB.Spec.PngModel.Inflate.h_mode UB.Spec.PngModel.Inflate.h_last UB.Spec.PngModel.Inflate.h_wrap
       UB.Spec.PngModel.Inflate.h_havedict UB.Spec.PngModel.Inflate.h_flags UB.Spec.PngModel.Inflate.h_dmax
         UB.Spec.PngModel.Inflate.h_check UB.Spec.PngModel.Inflate.h_total UB.Spec.PngModel.Inflate.h_head].
  destruct Hh as (Hm & _ & Hh).
  exact (conj (conj Hm (conj eq_refl Hh)) (conj Hw (conj Hc (conj Ht Hb)))).
Qed.

Lemma icr_length : forall s st v,
  ist_core_rel s st -> ist_core_rel (ubsan_halts.ZlibSpec.zmodel.InflateState.iset_length s v)
    (UB.Spec.PngModel.Inflate.set_length st v).
Proof.
  intros s st v (Hh & Hw & Hc & Ht & Hb).
  unfold ist_core_rel. unfold hdr_rel, win_rel, cur_rel, tab_rel, bld_rel in *.
  autorewrite with s5i_length.
  cbn [UB.Spec.PngModel.Inflate.set_length UB.Spec.PngModel.Inflate.s_hdr UB.Spec.PngModel.Inflate.s_win
    UB.Spec.PngModel.Inflate.s_cur UB.Spec.PngModel.Inflate.s_tab UB.Spec.PngModel.Inflate.s_bld
    UB.Spec.PngModel.Inflate.u_length UB.Spec.PngModel.Inflate.u_offset
       UB.Spec.PngModel.Inflate.u_extra UB.Spec.PngModel.Inflate.u_back UB.Spec.PngModel.Inflate.u_was].
  destruct Hc as (_ & Hc).
  exact (conj Hh (conj Hw (conj (conj eq_refl Hc) (conj Ht Hb)))).
Qed.

Lemma icr_fixed : forall s st,
  ist_core_rel s st -> ist_core_rel (ubsan_halts.ZlibSpec.zmodel.InflateArms.fixedtables s)
    (UB.Spec.PngModel.Inflate.fixedtables st).
Proof.
  intros s st (Hh & Hw & Hc & Ht & Hb).
  unfold ubsan_halts.ZlibSpec.zmodel.InflateArms.fixedtables, UB.Spec.PngModel.Inflate.fixedtables, ist_core_rel.
  unfold hdr_rel, win_rel, cur_rel, tab_rel, bld_rel in *.
  autorewrite with s5i_distbits s5i_distcode s5i_lenbits s5i_lencode.
  cbn [UB.Spec.PngModel.Inflate.set_distbits UB.Spec.PngModel.Inflate.set_distcode UB.Spec.PngModel.Inflate.set_lenbits
    UB.Spec.PngModel.Inflate.set_lencode UB.Spec.PngModel.Inflate.s_hdr UB.Spec.PngModel.Inflate.s_win
    UB.Spec.PngModel.Inflate.s_cur
       UB.Spec.PngModel.Inflate.s_tab UB.Spec.PngModel.Inflate.s_bld UB.Spec.PngModel.Inflate.t_lencode
         UB.Spec.PngModel.Inflate.t_distcode UB.Spec.PngModel.Inflate.t_lenbits UB.Spec.PngModel.Inflate.t_distbits
         UB.Spec.PngModel.Inflate.t_next
       UB.Spec.PngModel.Inflate.t_codes UB.Spec.PngModel.Inflate.t_sane].
  destruct Ht as (_ & _ & _ & _ & Ht).
  refine (conj Hh (conj Hw (conj Hc (conj _ Hb)))).
  split; [exact I|]. split; [exact I|]. split; [reflexivity|]. split; [reflexivity|]. exact Ht.
Qed.

Lemma icore_mode : forall w q m,
  icore w q -> UB.Spec.PngModel.Inflate.q_mode q <> UB.Spec.PngModel.Inflate.M_HEAD ->
  icore (ubsan_halts.ZlibSpec.zmodel.InflateState.wset_s w (ubsan_halts.ZlibSpec.zmodel.InflateState.iset_mode
    (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w) (UB.Spec.PngModel.Inflate.m_val m)))
    (UB.Spec.PngModel.Inflate.qmode q m).
Proof.
  intros w q m H Hq.
  pose proof (icore_flags w q H) as Hfl. pose proof (icore_codes w q H) as Hcd.
  pose proof (icore_mode_nh w q H Hq) as Hnh.
  unfold UB.Spec.PngModel.Inflate.qmode.
  apply icore_st; [exact H | exact (icr_mode _ _ m (icore_core w q H)) | ..];
    autorewrite with s5i_mode; try reflexivity.
  - apply (fclause_keep (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w)); [exact Hfl | exact Hnh | reflexivity ..].
  - cbn [UB.Spec.PngModel.Inflate.set_mode UB.Spec.PngModel.Inflate.s_tab]. exact Hcd.
Qed.

(** The same, with S5's mode constant ([ubsan_halts.ZlibSpec.zmodel.InflateState.CHECK], ...) as the arm spells it. *)
Lemma icore_modez : forall w q m z,
  icore w q -> z = UB.Spec.PngModel.Inflate.m_val m -> UB.Spec.PngModel.Inflate.q_mode q <>
    UB.Spec.PngModel.Inflate.M_HEAD ->
  icore (ubsan_halts.ZlibSpec.zmodel.InflateState.wset_s w (ubsan_halts.ZlibSpec.zmodel.InflateState.iset_mode
    (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w) z)) (UB.Spec.PngModel.Inflate.qmode q m).
Proof. intros w q m z H Ez Hq. subst z. exact (icore_mode w q m H Hq). Qed.

Lemma icore_last : forall w q v,
  icore w q -> icore (ubsan_halts.ZlibSpec.zmodel.InflateState.wset_s w
    (ubsan_halts.ZlibSpec.zmodel.InflateState.iset_last (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w) v))
    (UB.Spec.PngModel.Inflate.qset_st q (UB.Spec.PngModel.Inflate.set_last (UB.Spec.PngModel.Inflate.q_st q) v)).
Proof.
  intros w q v H.
  pose proof (icore_flags w q H) as Hfl. pose proof (icore_codes w q H) as Hcd.
  apply icore_st; [exact H | exact (icr_last _ _ v (icore_core w q H)) | ..];
    autorewrite with s5i_last; try reflexivity.
  - exact Hfl.
  - cbn [UB.Spec.PngModel.Inflate.set_last UB.Spec.PngModel.Inflate.s_tab]. exact Hcd.
Qed.

Lemma icore_length : forall w q v,
  icore w q ->
  icore (ubsan_halts.ZlibSpec.zmodel.InflateState.wset_s w (ubsan_halts.ZlibSpec.zmodel.InflateState.iset_length
    (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w) v)) (UB.Spec.PngModel.Inflate.qset_st q
    (UB.Spec.PngModel.Inflate.set_length (UB.Spec.PngModel.Inflate.q_st q) v)).
Proof.
  intros w q v H.
  pose proof (icore_flags w q H) as Hfl. pose proof (icore_codes w q H) as Hcd.
  apply icore_st; [exact H | exact (icr_length _ _ v (icore_core w q H)) | ..];
    autorewrite with s5i_length; try reflexivity.
  - exact Hfl.
  - cbn [UB.Spec.PngModel.Inflate.set_length UB.Spec.PngModel.Inflate.s_tab]. exact Hcd.
Qed.

Lemma icore_fixed : forall w q,
  icore w q ->
  icore (ubsan_halts.ZlibSpec.zmodel.InflateState.wset_s w (ubsan_halts.ZlibSpec.zmodel.InflateArms.fixedtables
    (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w))) (UB.Spec.PngModel.Inflate.qset_st q
    (UB.Spec.PngModel.Inflate.fixedtables (UB.Spec.PngModel.Inflate.q_st q))).
Proof.
  intros w q H.
  pose proof (icore_flags w q H) as Hfl. pose proof (icore_codes w q H) as Hcd.
  apply icore_st; [exact H | exact (icr_fixed _ _ (icore_core w q H)) | ..];
    unfold ubsan_halts.ZlibSpec.zmodel.InflateArms.fixedtables; autorewrite with s5i_distbits s5i_distcode s5i_lenbits
      s5i_lencode;
    try reflexivity.
  - exact Hfl.
  - cbn [UB.Spec.PngModel.Inflate.fixedtables UB.Spec.PngModel.Inflate.set_distbits
    UB.Spec.PngModel.Inflate.set_distcode UB.Spec.PngModel.Inflate.set_lenbits UB.Spec.PngModel.Inflate.set_lencode
    UB.Spec.PngModel.Inflate.s_tab
         UB.Spec.PngModel.Inflate.t_codes].
    exact Hcd.
Qed.

End RtBudS.
