(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* U twin of                           (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(* P4 merged UB world (pc-inflate           ,                     ): live references to the other side's twins re-pointed. *)
(* BridgeW twin of                           (md5                                 ), pc-inflate           , I3a; module paths only *)
(** * Bridge.Infl.IArmLitKit — the kit of pair I10 (helper pci-len): moving [icore] and the
    two decoding tables across the state writes the decode arms make.

    Every lemma here takes [icore w q] (or [icb w q] = [icore] + [tviews_blk]) to the same
    invariant after one write on both sides: a reader move ([wbr] / [qset_br]), one
    [ICur] field or the mode ([iset_*] / [set_*]), or the output buffer and the
    [put]/[left] registers ([T_outp], stated over projections so that it applies to any
    term shape the arms build).  The decode arms chain these lemmas forward along S5's
    statement sequence; RT's own state is then convertible to the end of the chain. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZlibSpec.zmodel.InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZlibSpec.zmodel.InflateFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.ZlibSpec.zmodel.InflateFastU.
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
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

(* ------------------------------------------------------------------------- *)
(* Arithmetic                                                                *)
(* ------------------------------------------------------------------------- *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Lemma k_wrap8_u8 : forall z, wrap8 z = Base.u8 z.
Proof. intros z. rewrite wrap8_mod. reflexivity. Qed.

Lemma k_wrap32_u32 : forall z, wrap32 z = Base.u32 z.
Proof. intros z. rewrite wrap32_mod. reflexivity. Qed.

Lemma k_swrap32_add : forall u v, swrap32 (swrap32 u + v) = swrap32 (u + v).
Proof.
  intros u v. unfold swrap32, two31. rewrite !wrap32_mod. f_equal.
  replace ((u + 2147483648) mod 2 ^ 32 - 2147483648 + v + 2147483648)
    with ((u + 2147483648) mod 2 ^ 32 + v) by ring.
  rewrite Z.add_mod_idemp_l by lia. f_equal. ring.
Qed.

Lemma k_swrap32_0 : swrap32 0 = 0.
Proof. reflexivity. Qed.

Lemma k_swrap32_m1 : swrap32 (-1) = -1.
Proof. reflexivity. Qed.

Lemma k_zok_ne_end : Base.Z_OK <> Base.Z_STREAM_END.
Proof. unfold Base.Z_OK, Base.Z_STREAM_END. discriminate. Qed.

(* ------------------------------------------------------------------------- *)
(* Tactics                                                                   *)
(* ------------------------------------------------------------------------- *)

End RtBudS.
Ltac icore_unf :=
  unfold icore, iw_rel, ist_core_rel, hdr_rel, win_rel, cur_rel, tab_rel, bld_rel, zstrm_rel.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

End RtBudS.
Ltac destr_all := repeat match goal with H : _ /\ _ |- _ => destruct H end.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.
End RtBudS.
Ltac split_all := repeat match goal with |- _ /\ _ => split end.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

End RtBudS.
Ltac rt_cbn :=
  cbn [UB.Spec.PngModel.Inflate.qset_st UB.Spec.PngModel.Inflate.qset_br UB.Spec.PngModel.Inflate.qset_ob
    UB.Spec.PngModel.Inflate.qset_z UB.Spec.PngModel.Inflate.qset_in UB.Spec.PngModel.Inflate.qset_out
    UB.Spec.PngModel.Inflate.qset_ret UB.Spec.PngModel.Inflate.qmode
       UB.Spec.PngModel.Inflate.set_mode UB.Spec.PngModel.Inflate.set_length UB.Spec.PngModel.Inflate.set_offset
         UB.Spec.PngModel.Inflate.set_extra UB.Spec.PngModel.Inflate.set_back UB.Spec.PngModel.Inflate.set_was
       UB.Spec.PngModel.Inflate.q_st UB.Spec.PngModel.Inflate.q_br UB.Spec.PngModel.Inflate.q_ob
         UB.Spec.PngModel.Inflate.q_z UB.Spec.PngModel.Inflate.q_in UB.Spec.PngModel.Inflate.q_out
         UB.Spec.PngModel.Inflate.q_ret UB.Spec.PngModel.Inflate.q_mode
       UB.Spec.PngModel.Inflate.s_hdr UB.Spec.PngModel.Inflate.s_win UB.Spec.PngModel.Inflate.s_cur
         UB.Spec.PngModel.Inflate.s_tab UB.Spec.PngModel.Inflate.s_bld UB.Spec.PngModel.Inflate.s_hold
         UB.Spec.PngModel.Inflate.s_bits
       UB.Spec.PngModel.Inflate.h_mode UB.Spec.PngModel.Inflate.h_last UB.Spec.PngModel.Inflate.h_wrap
         UB.Spec.PngModel.Inflate.h_havedict UB.Spec.PngModel.Inflate.h_flags UB.Spec.PngModel.Inflate.h_dmax
         UB.Spec.PngModel.Inflate.h_check UB.Spec.PngModel.Inflate.h_total UB.Spec.PngModel.Inflate.h_head
       UB.Spec.PngModel.Inflate.w_wbits UB.Spec.PngModel.Inflate.w_wsize UB.Spec.PngModel.Inflate.w_whave
         UB.Spec.PngModel.Inflate.w_wnext UB.Spec.PngModel.Inflate.w_alloc UB.Spec.PngModel.Inflate.w_win
       UB.Spec.PngModel.Inflate.u_length UB.Spec.PngModel.Inflate.u_offset UB.Spec.PngModel.Inflate.u_extra
         UB.Spec.PngModel.Inflate.u_back UB.Spec.PngModel.Inflate.u_was
       UB.Spec.PngModel.Inflate.t_lencode UB.Spec.PngModel.Inflate.t_distcode UB.Spec.PngModel.Inflate.t_lenbits
         UB.Spec.PngModel.Inflate.t_distbits UB.Spec.PngModel.Inflate.t_next UB.Spec.PngModel.Inflate.t_codes
         UB.Spec.PngModel.Inflate.t_sane
       UB.Spec.PngModel.Inflate.b_ncode UB.Spec.PngModel.Inflate.b_nlen UB.Spec.PngModel.Inflate.b_ndist
         UB.Spec.PngModel.Inflate.b_have UB.Spec.PngModel.Inflate.b_lens UB.Spec.PngModel.Inflate.b_work
       UB.Spec.PngModel.Inflate.o_buf UB.Spec.PngModel.Inflate.o_put UB.Spec.PngModel.Inflate.o_left
         UB.Spec.PngModel.Inflate.z_tin UB.Spec.PngModel.Inflate.z_tout UB.Spec.PngModel.Inflate.z_adler
         UB.Spec.PngModel.Inflate.z_dtype UB.Spec.PngModel.Inflate.z_msg].
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

(* ------------------------------------------------------------------------- *)
(* Facts read off [icore]                                                    *)
(* ------------------------------------------------------------------------- *)

Lemma icore_mode : forall w q, icore w q -> ubsan_halts.ZlibSpec.zmodel.InflateState.is_mode
  (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w) = UB.Spec.PngModel.Inflate.m_val (UB.Spec.PngModel.Inflate.q_mode q).
Proof. intros w q H. exact (proj1 (proj1 (proj1 (proj1 H)))). Qed.

Lemma icore_cur : forall w q, icore w q -> cur_rel (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w)
  (UB.Spec.PngModel.Inflate.s_cur (UB.Spec.PngModel.Inflate.q_st q)).
Proof. intros w q H. exact (proj1 (proj2 (proj2 (proj1 (proj1 H))))). Qed.

Lemma icore_ret : forall w q, icore w q -> UB.Spec.PngModel.Inflate.q_ret q = Base.Z_OK.
Proof. intros w q H. exact (proj1 (proj2 H)). Qed.

Lemma icore_regs : forall w q, icore w q ->
  ubsan_halts.ZlibSpec.zmodel.InflateState.ir_put (ubsan_halts.ZlibSpec.zmodel.InflateState.w_r w) =
    UB.Spec.PngModel.Inflate.o_put (UB.Spec.PngModel.Inflate.q_ob q) /\ ubsan_halts.ZlibSpec.zmodel.InflateState.ir_left
    (ubsan_halts.ZlibSpec.zmodel.InflateState.w_r w) = UB.Spec.PngModel.Inflate.o_left (UB.Spec.PngModel.Inflate.q_ob q)
  /\ ubsan_halts.ZlibSpec.zmodel.InflateState.ir_have (ubsan_halts.ZlibSpec.zmodel.InflateState.w_r w) = ZBitsIn.br_have
    (UB.Spec.PngModel.Inflate.q_br q) /\ ubsan_halts.ZlibSpec.zmodel.InflateState.ir_out
    (ubsan_halts.ZlibSpec.zmodel.InflateState.w_r w) = UB.Spec.PngModel.Inflate.q_out q
  /\ 0 <= ubsan_halts.ZlibSpec.zmodel.InflateState.ir_put (ubsan_halts.ZlibSpec.zmodel.InflateState.w_r w) /\ 0 <=
    ubsan_halts.ZlibSpec.zmodel.InflateState.ir_left (ubsan_halts.ZlibSpec.zmodel.InflateState.w_r w)
  /\ ubsan_halts.ZlibSpec.zmodel.InflateState.ir_put (ubsan_halts.ZlibSpec.zmodel.InflateState.w_r w) +
    ubsan_halts.ZlibSpec.zmodel.InflateState.ir_left (ubsan_halts.ZlibSpec.zmodel.InflateState.w_r w) < 2 ^ 64
  /\ ubsan_halts.ZlibSpec.zmodel.InflateState.ir_out (ubsan_halts.ZlibSpec.zmodel.InflateState.w_r w) =
    ubsan_halts.ZlibSpec.zmodel.InflateState.ir_put (ubsan_halts.ZlibSpec.zmodel.InflateState.w_r w) +
    ubsan_halts.ZlibSpec.zmodel.InflateState.ir_left (ubsan_halts.ZlibSpec.zmodel.InflateState.w_r w).
Proof.
  intros w q H. revert H. icore_unf. cbv zeta. intros H. destr_all.
  split_all; assumption.
Qed.

Lemma icore_win : forall w q, icore w q ->
  ubsan_halts.ZlibSpec.zmodel.InflateState.is_whave (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w) = 0 /\
    UB.Spec.PngModel.Inflate.w_whave (UB.Spec.PngModel.Inflate.s_win (UB.Spec.PngModel.Inflate.q_st q)) = 0
  /\ ubsan_halts.ZlibSpec.zmodel.InflateState.is_sane (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w) = 1 /\
    UB.Spec.PngModel.Inflate.t_sane (UB.Spec.PngModel.Inflate.s_tab (UB.Spec.PngModel.Inflate.q_st q)) = 1.
Proof.
  intros w q H. revert H. icore_unf. cbv zeta. intros H. destr_all.
  split_all; congruence.
Qed.

(** The whole output buffer, written prefix and zeroed tail, agrees. *)
Lemma icore_outbuf : forall w q, icore w q ->
  arr_len (ubsan_halts.ZlibSpec.zmodel.InflateState.ic_outbuf (ubsan_halts.ZlibSpec.zmodel.InflateState.w_c w)) =
    ubsan_halts.ZlibSpec.zmodel.InflateState.ir_put (ubsan_halts.ZlibSpec.zmodel.InflateState.w_r w) +
    ubsan_halts.ZlibSpec.zmodel.InflateState.ir_left (ubsan_halts.ZlibSpec.zmodel.InflateState.w_r w)
  /\ arr_rel (ubsan_halts.ZlibSpec.zmodel.InflateState.ic_outbuf (ubsan_halts.ZlibSpec.zmodel.InflateState.w_c w))
    (UB.Spec.PngModel.Inflate.o_buf (UB.Spec.PngModel.Inflate.q_ob q)) 0
             (ubsan_halts.ZlibSpec.zmodel.InflateState.ir_put (ubsan_halts.ZlibSpec.zmodel.InflateState.w_r w) +
               ubsan_halts.ZlibSpec.zmodel.InflateState.ir_left (ubsan_halts.ZlibSpec.zmodel.InflateState.w_r w)).
Proof.
  intros w q H. revert H. icore_unf. cbv zeta. intros H. destr_all.
  split; [assumption|].
  intros i Hi. destruct (Z.lt_ge_cases i (ubsan_halts.ZlibSpec.zmodel.InflateState.ir_put
    (ubsan_halts.ZlibSpec.zmodel.InflateState.w_r w))) as [L|L].
  - match goal with Hr : arr_rel _ _ 0 (ubsan_halts.ZlibSpec.zmodel.InflateState.ir_put _) |- _ => apply Hr; lia end.
  - match goal with Hr : arr_rel _ _ (ubsan_halts.ZlibSpec.zmodel.InflateState.ir_put _) _ |- _ => apply Hr; lia end.
Qed.

Lemma mval_ne_head : forall m, m <> UB.Spec.PngModel.Inflate.M_HEAD -> UB.Spec.PngModel.Inflate.m_val m <>
  ubsan_halts.ZlibSpec.zmodel.InflateState.HEAD.
Proof.
  intros m Hm. unfold ubsan_halts.ZlibSpec.zmodel.InflateState.HEAD.
  destruct m; cbn [UB.Spec.PngModel.Inflate.m_val]; first [discriminate | exfalso; apply Hm; reflexivity].
Qed.

Lemma icore_not_head : forall w q, icore w q -> UB.Spec.PngModel.Inflate.q_mode q <> UB.Spec.PngModel.Inflate.M_HEAD ->
  ubsan_halts.ZlibSpec.zmodel.InflateState.is_mode (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w) <>
    ubsan_halts.ZlibSpec.zmodel.InflateState.HEAD.
Proof. intros w q H Hm. rewrite (icore_mode w q H). apply mval_ne_head. exact Hm. Qed.

Lemma icore_obytes : forall w q, icore w q -> zbytes (UB.Spec.PngModel.Inflate.o_buf (UB.Spec.PngModel.Inflate.q_ob q)).
Proof.
  intros w q H. unfold icore in H. cbv zeta in H.
  repeat match type of H with _ /\ (_ /\ _) => apply proj2 in H end. exact (proj2 H).
Qed.

Lemma icore_wbytes : forall w q, icore w q -> zbytes (UB.Spec.PngModel.Inflate.w_win (UB.Spec.PngModel.Inflate.s_win
  (UB.Spec.PngModel.Inflate.q_st q))).
Proof.
  intros w q H. unfold icore in H. cbv zeta in H.
  repeat match type of H with _ /\ (_ /\ _) => apply proj2 in H end. exact (proj1 H).
Qed.

Lemma u8_byte : forall v, 0 <= Base.u8 v < 256.
Proof. intros v. unfold Base.u8. apply Z.mod_pos_bound. lia. Qed.

(* ------------------------------------------------------------------------- *)
(* Leaves and BAD targets                                                    *)
(* ------------------------------------------------------------------------- *)

Lemma step_ok_leave_ok : forall sr q', UB.Spec.PngModel.Inflate.q_ret q' = Base.Z_OK -> step_ok sr
  (UB.Spec.PngModel.Inflate.InfLeave q').
Proof.
  intros sr q' H. unfold step_ok. intros H'. exfalso. apply k_zok_ne_end. congruence.
Qed.

Lemma step_ok_bad : forall sr q', UB.Spec.PngModel.Inflate.q_mode q' = UB.Spec.PngModel.Inflate.M_BAD -> step_ok sr
  (UB.Spec.PngModel.Inflate.InfCont q').
Proof. intros sr q' H. unfold step_ok. intros H'. contradiction. Qed.

Lemma step_ok_cont : forall w' q', inv w' q' -> step_ok (ubsan_halts.ZlibSpec.zmodel.InflateState.ARun tt w')
  (UB.Spec.PngModel.Inflate.InfCont q').
Proof. intros w' q' H. unfold step_ok. intros _. exists w'. split; [reflexivity|exact H]. Qed.

Lemma qbad_mode : forall q m, UB.Spec.PngModel.Inflate.q_mode (UB.Spec.PngModel.Inflate.qbad q m) =
  UB.Spec.PngModel.Inflate.M_BAD.
Proof. reflexivity. Qed.

(* ------------------------------------------------------------------------- *)
(* The tables                                                                *)
(* ------------------------------------------------------------------------- *)

Lemma code_at_codes : forall s s' p, ubsan_halts.ZlibSpec.zmodel.InflateState.is_codes s' =
  ubsan_halts.ZlibSpec.zmodel.InflateState.is_codes s -> ubsan_halts.ZlibSpec.zmodel.InflateState.code_at s' p =
  ubsan_halts.ZlibSpec.zmodel.InflateState.code_at s p.
Proof. intros s s' p H. unfold ubsan_halts.ZlibSpec.zmodel.InflateState.code_at. rewrite H. reflexivity. Qed.

Lemma tbl_of_tab : forall st st' r, UB.Spec.PngModel.Inflate.s_tab st' = UB.Spec.PngModel.Inflate.s_tab st ->
  UB.Spec.PngModel.Inflate.tbl_of st' r = UB.Spec.PngModel.Inflate.tbl_of st r.
Proof. intros st st' r H. unfold UB.Spec.PngModel.Inflate.tbl_of. rewrite H. reflexivity. Qed.

Lemma tvb_tr : forall w q w' q', tviews_blk w q ->
  ubsan_halts.ZlibSpec.zmodel.InflateState.is_codes (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w') =
    ubsan_halts.ZlibSpec.zmodel.InflateState.is_codes (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w) ->
  ubsan_halts.ZlibSpec.zmodel.InflateState.is_lencode (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w') =
    ubsan_halts.ZlibSpec.zmodel.InflateState.is_lencode (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w) ->
  ubsan_halts.ZlibSpec.zmodel.InflateState.is_distcode (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w') =
    ubsan_halts.ZlibSpec.zmodel.InflateState.is_distcode (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w) ->
  ubsan_halts.ZlibSpec.zmodel.InflateState.is_lenbits (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w') =
    ubsan_halts.ZlibSpec.zmodel.InflateState.is_lenbits (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w) ->
  ubsan_halts.ZlibSpec.zmodel.InflateState.is_distbits (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w') =
    ubsan_halts.ZlibSpec.zmodel.InflateState.is_distbits (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w) ->
  UB.Spec.PngModel.Inflate.s_tab (UB.Spec.PngModel.Inflate.q_st q') = UB.Spec.PngModel.Inflate.s_tab
    (UB.Spec.PngModel.Inflate.q_st q) ->
  tviews_blk w' q'.
Proof.
  intros w q w' q' H Hc Hl Hd Hlb Hdb Ht. unfold tviews_blk in *. cbv zeta in *.
  rewrite Hl, Hd, Hlb, Hdb, Ht.
  rewrite !(code_at_codes (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w) (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s
    w') _ Hc).
  rewrite !(tbl_of_tab (UB.Spec.PngModel.Inflate.q_st q) (UB.Spec.PngModel.Inflate.q_st q') _ Ht).
  exact H.
Qed.

(** [icore] + the two tables: the invariant of the Huffman-block modes. *)
Definition icb (w : ubsan_halts.ZlibSpec.zmodel.InflateState.iw) (q : UB.Spec.PngModel.Inflate.InfSt) : Prop := icore w
  q /\ tviews_blk w q.

Lemma icb_brel : forall w q, icb w q -> brel w (UB.Spec.PngModel.Inflate.q_br q).
Proof. intros w q [H _]. exact (icore_brel w q H). Qed.

(** [inv] at the target modes of the decode arms. *)
Lemma inv_blk : forall w q, icb w q ->
  UB.Spec.PngModel.Inflate.q_mode q = UB.Spec.PngModel.Inflate.M_LEN \/ UB.Spec.PngModel.Inflate.q_mode q =
    UB.Spec.PngModel.Inflate.M_LIT \/ UB.Spec.PngModel.Inflate.q_mode q = UB.Spec.PngModel.Inflate.M_LEN_ -> inv w q.
Proof.
  intros w q [H T] Hm. split; [exact H|]. unfold imode.
  destruct Hm as [E|[E|E]]; rewrite E; exact T.
Qed.

Lemma inv_type : forall w q, icore w q -> UB.Spec.PngModel.Inflate.q_mode q = UB.Spec.PngModel.Inflate.M_TYPE -> inv w
  q.
Proof. intros w q H Hm. split; [exact H|]. unfold imode. rewrite Hm. exact I. Qed.

Lemma inv_match : forall w q, icb w q -> UB.Spec.PngModel.Inflate.q_mode q = UB.Spec.PngModel.Inflate.M_MATCH ->
  0 <= UB.Spec.PngModel.Inflate.u_length (UB.Spec.PngModel.Inflate.s_cur (UB.Spec.PngModel.Inflate.q_st q)) <= 258 -> 1
    <= UB.Spec.PngModel.Inflate.u_offset (UB.Spec.PngModel.Inflate.s_cur (UB.Spec.PngModel.Inflate.q_st q)) <= 32768 ->
  inv w q.
Proof.
  intros w q [H T] Hm HL HO. split; [exact H|]. unfold imode. rewrite Hm.
  pose proof (icore_cur w q H) as (EL & EO & _). rewrite EL, EO. tauto.
Qed.

(* ------------------------------------------------------------------------- *)
(* One write, both sides                                                     *)
(* ------------------------------------------------------------------------- *)

End RtBudS.
Ltac tclose := split_all; first [assumption | reflexivity | (intros _; auto)].
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Lemma T_mode : forall w q v m, icore w q -> ubsan_halts.ZlibSpec.zmodel.InflateState.is_mode
  (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w) <> ubsan_halts.ZlibSpec.zmodel.InflateState.HEAD -> v =
  UB.Spec.PngModel.Inflate.m_val m ->
  icore (ubsan_halts.ZlibSpec.zmodel.InflateState.wset_s w (ubsan_halts.ZlibSpec.zmodel.InflateState.iset_mode
    (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w) v)) (UB.Spec.PngModel.Inflate.qmode q m).
Proof.
  intros w q v m H Hm ->. revert H. unfold UB.Spec.PngModel.Inflate.qmode. icore_unf. cbv zeta.
  autorewrite with s5w s5i_mode. rt_cbn. intros H. destr_all. tclose.
Qed.

Lemma T_length : forall w q v v', icore w q -> v = v' ->
  icore (ubsan_halts.ZlibSpec.zmodel.InflateState.wset_s w (ubsan_halts.ZlibSpec.zmodel.InflateState.iset_length
    (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w) v)) (UB.Spec.PngModel.Inflate.qset_st q
    (UB.Spec.PngModel.Inflate.set_length (UB.Spec.PngModel.Inflate.q_st q) v')).
Proof.
  intros w q v v' H <-. revert H. icore_unf. cbv zeta.
  autorewrite with s5w s5i_length. rt_cbn. intros H. destr_all. tclose.
Qed.

Lemma T_offset : forall w q v v', icore w q -> v = v' ->
  icore (ubsan_halts.ZlibSpec.zmodel.InflateState.wset_s w (ubsan_halts.ZlibSpec.zmodel.InflateState.iset_offset
    (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w) v)) (UB.Spec.PngModel.Inflate.qset_st q
    (UB.Spec.PngModel.Inflate.set_offset (UB.Spec.PngModel.Inflate.q_st q) v')).
Proof.
  intros w q v v' H <-. revert H. icore_unf. cbv zeta.
  autorewrite with s5w s5i_offset. rt_cbn. intros H. destr_all. tclose.
Qed.

Lemma T_extra : forall w q v v', icore w q -> v = v' ->
  icore (ubsan_halts.ZlibSpec.zmodel.InflateState.wset_s w (ubsan_halts.ZlibSpec.zmodel.InflateState.iset_extra
    (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w) v)) (UB.Spec.PngModel.Inflate.qset_st q
    (UB.Spec.PngModel.Inflate.set_extra (UB.Spec.PngModel.Inflate.q_st q) v')).
Proof.
  intros w q v v' H <-. revert H. icore_unf. cbv zeta.
  autorewrite with s5w s5i_extra. rt_cbn. intros H. destr_all. tclose.
Qed.

Lemma T_offext : forall w q v1 v1' v2 v2', icore w q -> v1 = v1' -> v2 = v2' ->
  icore (ubsan_halts.ZlibSpec.zmodel.InflateState.wset_s w (ubsan_halts.ZlibSpec.zmodel.InflateState.iset_extra
    (ubsan_halts.ZlibSpec.zmodel.InflateState.iset_offset (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w) v1) v2))
        (UB.Spec.PngModel.Inflate.qset_st q (UB.Spec.PngModel.Inflate.set_extra (UB.Spec.PngModel.Inflate.set_offset
          (UB.Spec.PngModel.Inflate.q_st q) v1') v2')).
Proof.
  intros w q v1 v1' v2 v2' H <- <-. revert H. icore_unf. cbv zeta.
  autorewrite with s5w s5i_extra s5i_offset. rt_cbn. intros H. destr_all. tclose.
Qed.

Lemma T_was : forall w q v v', icore w q -> v = v' ->
  icore (ubsan_halts.ZlibSpec.zmodel.InflateState.wset_s w (ubsan_halts.ZlibSpec.zmodel.InflateState.iset_was
    (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w) v)) (UB.Spec.PngModel.Inflate.qset_st q
    (UB.Spec.PngModel.Inflate.set_was (UB.Spec.PngModel.Inflate.q_st q) v')).
Proof.
  intros w q v v' H <-. revert H. icore_unf. cbv zeta.
  autorewrite with s5w s5i_was. rt_cbn. intros H. destr_all. tclose.
Qed.

Lemma T_back : forall w q v v', icore w q -> v = swrap32 v' ->
  icore (ubsan_halts.ZlibSpec.zmodel.InflateState.wset_s w (ubsan_halts.ZlibSpec.zmodel.InflateState.iset_back
    (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w) v)) (UB.Spec.PngModel.Inflate.qset_st q
    (UB.Spec.PngModel.Inflate.set_back (UB.Spec.PngModel.Inflate.q_st q) v')).
Proof.
  intros w q v v' H ->. revert H. icore_unf. cbv zeta.
  autorewrite with s5w s5i_back. rt_cbn. intros H. destr_all. tclose.
Qed.

Lemma T_addback : forall w q v, icore w q ->
  icore (ubsan_halts.ZlibSpec.zmodel.InflateState.wset_s w (ubsan_halts.ZlibSpec.zmodel.InflateState.iset_back
    (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w) (swrap32 (ubsan_halts.ZlibSpec.zmodel.InflateState.is_back
    (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w) + v))))
        (UB.Spec.PngModel.Inflate.qset_st q (UB.Spec.PngModel.Inflate.set_back (UB.Spec.PngModel.Inflate.q_st q)
          (UB.Spec.PngModel.Inflate.u_back (UB.Spec.PngModel.Inflate.s_cur (UB.Spec.PngModel.Inflate.q_st q)) + v))).
Proof.
  intros w q v H. apply T_back; [exact H|].
  pose proof (icore_cur w q H) as (_ & _ & _ & Hb & _). rewrite Hb. apply k_swrap32_add.
Qed.

(** The reader moves.  [bnx] is [bits - 8 next]: it never grows (a pull adds 8 to both
    sides, a drop lowers [bits]), which keeps [bits <= 8 next]. *)
Definition bnx (b : ZBitsIn.BR) : Z := ZBitsIn.br_bits b - 8 * ZBitsIn.br_next b.

Lemma T_br : forall w q b', icore w q -> brel (wbr w b') b' ->
  ZBitsIn.br_in b' = ZBitsIn.br_in (UB.Spec.PngModel.Inflate.q_br q) ->
  ZBitsIn.br_next b' + ZBitsIn.br_have b' = ZBitsIn.br_next (UB.Spec.PngModel.Inflate.q_br q) + ZBitsIn.br_have
    (UB.Spec.PngModel.Inflate.q_br q) ->
  bnx b' <= bnx (UB.Spec.PngModel.Inflate.q_br q) ->
  icore (wbr w b') (UB.Spec.PngModel.Inflate.qset_br q b').
Proof.
  intros w q b' H Hb Hin Hsum Hbnx. unfold bnx in Hbnx. unfold brel in Hb.
  revert H Hb. icore_unf. cbv zeta. rewrite !wbr_s, !wbr_c, !wbr_r. setbr_cbn. rt_cbn.
  intros H Hb. destr_all. rewrite Hin.
  split_all; first [assumption | reflexivity | lia].
Qed.

(** Output-buffer and register writes, over projections. *)
Lemma T_outp : forall w q w' q',
  icore w q ->
  ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w' = ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w ->
  UB.Spec.PngModel.Inflate.q_st q' = UB.Spec.PngModel.Inflate.q_st q -> UB.Spec.PngModel.Inflate.q_z q' =
    UB.Spec.PngModel.Inflate.q_z q -> UB.Spec.PngModel.Inflate.q_br q' = UB.Spec.PngModel.Inflate.q_br q ->
  UB.Spec.PngModel.Inflate.q_in q' = UB.Spec.PngModel.Inflate.q_in q -> UB.Spec.PngModel.Inflate.q_out q' =
    UB.Spec.PngModel.Inflate.q_out q -> UB.Spec.PngModel.Inflate.q_ret q' = UB.Spec.PngModel.Inflate.q_ret q ->
  ubsan_halts.ZlibSpec.zmodel.InflateState.ic_input (ubsan_halts.ZlibSpec.zmodel.InflateState.w_c w') =
    ubsan_halts.ZlibSpec.zmodel.InflateState.ic_input (ubsan_halts.ZlibSpec.zmodel.InflateState.w_c w) ->
  ubsan_halts.ZlibSpec.zmodel.InflateState.ic_total_in (ubsan_halts.ZlibSpec.zmodel.InflateState.w_c w') =
    ubsan_halts.ZlibSpec.zmodel.InflateState.ic_total_in (ubsan_halts.ZlibSpec.zmodel.InflateState.w_c w) ->
  ubsan_halts.ZlibSpec.zmodel.InflateState.ic_total_out (ubsan_halts.ZlibSpec.zmodel.InflateState.w_c w') =
    ubsan_halts.ZlibSpec.zmodel.InflateState.ic_total_out (ubsan_halts.ZlibSpec.zmodel.InflateState.w_c w) ->
  ubsan_halts.ZlibSpec.zmodel.InflateState.ic_adler (ubsan_halts.ZlibSpec.zmodel.InflateState.w_c w') =
    ubsan_halts.ZlibSpec.zmodel.InflateState.ic_adler (ubsan_halts.ZlibSpec.zmodel.InflateState.w_c w) ->
  ubsan_halts.ZlibSpec.zmodel.InflateState.ic_data_type (ubsan_halts.ZlibSpec.zmodel.InflateState.w_c w') =
    ubsan_halts.ZlibSpec.zmodel.InflateState.ic_data_type (ubsan_halts.ZlibSpec.zmodel.InflateState.w_c w) ->
  ubsan_halts.ZlibSpec.zmodel.InflateState.ir_next (ubsan_halts.ZlibSpec.zmodel.InflateState.w_r w') =
    ubsan_halts.ZlibSpec.zmodel.InflateState.ir_next (ubsan_halts.ZlibSpec.zmodel.InflateState.w_r w) ->
  ubsan_halts.ZlibSpec.zmodel.InflateState.ir_have (ubsan_halts.ZlibSpec.zmodel.InflateState.w_r w') =
    ubsan_halts.ZlibSpec.zmodel.InflateState.ir_have (ubsan_halts.ZlibSpec.zmodel.InflateState.w_r w) ->
  ubsan_halts.ZlibSpec.zmodel.InflateState.ir_hold (ubsan_halts.ZlibSpec.zmodel.InflateState.w_r w') =
    ubsan_halts.ZlibSpec.zmodel.InflateState.ir_hold (ubsan_halts.ZlibSpec.zmodel.InflateState.w_r w) ->
  ubsan_halts.ZlibSpec.zmodel.InflateState.ir_bits (ubsan_halts.ZlibSpec.zmodel.InflateState.w_r w') =
    ubsan_halts.ZlibSpec.zmodel.InflateState.ir_bits (ubsan_halts.ZlibSpec.zmodel.InflateState.w_r w) ->
  ubsan_halts.ZlibSpec.zmodel.InflateState.ir_in (ubsan_halts.ZlibSpec.zmodel.InflateState.w_r w') =
    ubsan_halts.ZlibSpec.zmodel.InflateState.ir_in (ubsan_halts.ZlibSpec.zmodel.InflateState.w_r w) ->
  ubsan_halts.ZlibSpec.zmodel.InflateState.ir_out (ubsan_halts.ZlibSpec.zmodel.InflateState.w_r w') =
    ubsan_halts.ZlibSpec.zmodel.InflateState.ir_out (ubsan_halts.ZlibSpec.zmodel.InflateState.w_r w) ->
  ubsan_halts.ZlibSpec.zmodel.InflateState.ir_ret (ubsan_halts.ZlibSpec.zmodel.InflateState.w_r w') =
    ubsan_halts.ZlibSpec.zmodel.InflateState.ir_ret (ubsan_halts.ZlibSpec.zmodel.InflateState.w_r w) ->
  arr_len (ubsan_halts.ZlibSpec.zmodel.InflateState.ic_outbuf (ubsan_halts.ZlibSpec.zmodel.InflateState.w_c w')) =
    arr_len (ubsan_halts.ZlibSpec.zmodel.InflateState.ic_outbuf (ubsan_halts.ZlibSpec.zmodel.InflateState.w_c w)) ->
  ubsan_halts.ZlibSpec.zmodel.InflateState.ir_put (ubsan_halts.ZlibSpec.zmodel.InflateState.w_r w') =
    UB.Spec.PngModel.Inflate.o_put (UB.Spec.PngModel.Inflate.q_ob q') ->
    ubsan_halts.ZlibSpec.zmodel.InflateState.ir_left (ubsan_halts.ZlibSpec.zmodel.InflateState.w_r w') =
    UB.Spec.PngModel.Inflate.o_left (UB.Spec.PngModel.Inflate.q_ob q') ->
  0 <= ubsan_halts.ZlibSpec.zmodel.InflateState.ir_put (ubsan_halts.ZlibSpec.zmodel.InflateState.w_r w') -> 0 <=
    ubsan_halts.ZlibSpec.zmodel.InflateState.ir_left (ubsan_halts.ZlibSpec.zmodel.InflateState.w_r w') ->
  ubsan_halts.ZlibSpec.zmodel.InflateState.ir_put (ubsan_halts.ZlibSpec.zmodel.InflateState.w_r w') +
    ubsan_halts.ZlibSpec.zmodel.InflateState.ir_left (ubsan_halts.ZlibSpec.zmodel.InflateState.w_r w') =
    ubsan_halts.ZlibSpec.zmodel.InflateState.ir_put (ubsan_halts.ZlibSpec.zmodel.InflateState.w_r w) +
    ubsan_halts.ZlibSpec.zmodel.InflateState.ir_left (ubsan_halts.ZlibSpec.zmodel.InflateState.w_r w) ->
  arr_rel (ubsan_halts.ZlibSpec.zmodel.InflateState.ic_outbuf (ubsan_halts.ZlibSpec.zmodel.InflateState.w_c w'))
    (UB.Spec.PngModel.Inflate.o_buf (UB.Spec.PngModel.Inflate.q_ob q')) 0
          (ubsan_halts.ZlibSpec.zmodel.InflateState.ir_put (ubsan_halts.ZlibSpec.zmodel.InflateState.w_r w') +
            ubsan_halts.ZlibSpec.zmodel.InflateState.ir_left (ubsan_halts.ZlibSpec.zmodel.InflateState.w_r w')) ->
  zbytes (UB.Spec.PngModel.Inflate.o_buf (UB.Spec.PngModel.Inflate.q_ob q')) ->
  icore w' q'.
Proof.
  intros w q w' q' H Hs Hst Hz Hbr Hqin Hqout Hqret Hci Hcti Hcto Hca Hcd Hn Hv Hh Hb Hi Ho Hr
    Hlen Hput Hleft Hp0 Hl0 Hsum Hrel Hby. unfold zbytes in Hby.
  revert H. icore_unf. cbv zeta.
  rewrite Hs, Hst, Hz, Hbr, Hqin, Hqout, Hqret, Hci, Hcti, Hcto, Hca, Hcd, Hn, Hv, Hh, Hb, Hi, Ho, Hr.
  intros H. destr_all.
  split_all; first [assumption | lia | idtac].
  - refine (arr_rel_narrow _ _ _ _ _ _ _ _ Hrel); lia.
  - refine (arr_rel_narrow _ _ _ _ _ _ _ _ Hrel); lia.
Qed.

(* ------------------------------------------------------------------------- *)
(* The same writes on [icb]                                                  *)
(* ------------------------------------------------------------------------- *)

End RtBudS.
Ltac tvb_go H :=
  apply (tvb_tr _ _ _ _ H);
  first [ autorewrite with s5w s5i_mode s5i_length s5i_offset s5i_extra s5i_back s5i_was;
          rewrite ?wbr_s; reflexivity
        | reflexivity ].
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Lemma B_mode : forall w q v m, icb w q -> ubsan_halts.ZlibSpec.zmodel.InflateState.is_mode
  (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w) <> ubsan_halts.ZlibSpec.zmodel.InflateState.HEAD -> v =
  UB.Spec.PngModel.Inflate.m_val m ->
  icb (ubsan_halts.ZlibSpec.zmodel.InflateState.wset_s w (ubsan_halts.ZlibSpec.zmodel.InflateState.iset_mode
    (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w) v)) (UB.Spec.PngModel.Inflate.qmode q m).
Proof.
  intros w q v m [H T] Hm Hv. split; [apply T_mode; assumption|].
  apply (tvb_tr _ _ _ _ T); autorewrite with s5w s5i_mode; reflexivity.
Qed.

Lemma B_length : forall w q v v', icb w q -> v = v' ->
  icb (ubsan_halts.ZlibSpec.zmodel.InflateState.wset_s w (ubsan_halts.ZlibSpec.zmodel.InflateState.iset_length
    (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w) v)) (UB.Spec.PngModel.Inflate.qset_st q
    (UB.Spec.PngModel.Inflate.set_length (UB.Spec.PngModel.Inflate.q_st q) v')).
Proof.
  intros w q v v' [H T] Hv. split; [apply T_length; assumption|].
  apply (tvb_tr _ _ _ _ T); autorewrite with s5w s5i_length; reflexivity.
Qed.

Lemma B_extra : forall w q v v', icb w q -> v = v' ->
  icb (ubsan_halts.ZlibSpec.zmodel.InflateState.wset_s w (ubsan_halts.ZlibSpec.zmodel.InflateState.iset_extra
    (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w) v)) (UB.Spec.PngModel.Inflate.qset_st q
    (UB.Spec.PngModel.Inflate.set_extra (UB.Spec.PngModel.Inflate.q_st q) v')).
Proof.
  intros w q v v' [H T] Hv. split; [apply T_extra; assumption|].
  apply (tvb_tr _ _ _ _ T); autorewrite with s5w s5i_extra; reflexivity.
Qed.

Lemma B_offset : forall w q v v', icb w q -> v = v' ->
  icb (ubsan_halts.ZlibSpec.zmodel.InflateState.wset_s w (ubsan_halts.ZlibSpec.zmodel.InflateState.iset_offset
    (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w) v)) (UB.Spec.PngModel.Inflate.qset_st q
    (UB.Spec.PngModel.Inflate.set_offset (UB.Spec.PngModel.Inflate.q_st q) v')).
Proof.
  intros w q v v' [H T] Hv. split; [apply T_offset; assumption|].
  apply (tvb_tr _ _ _ _ T); autorewrite with s5w s5i_offset; reflexivity.
Qed.

Lemma B_offext : forall w q v1 v1' v2 v2', icb w q -> v1 = v1' -> v2 = v2' ->
  icb (ubsan_halts.ZlibSpec.zmodel.InflateState.wset_s w (ubsan_halts.ZlibSpec.zmodel.InflateState.iset_extra
    (ubsan_halts.ZlibSpec.zmodel.InflateState.iset_offset (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w) v1) v2))
      (UB.Spec.PngModel.Inflate.qset_st q (UB.Spec.PngModel.Inflate.set_extra (UB.Spec.PngModel.Inflate.set_offset
        (UB.Spec.PngModel.Inflate.q_st q) v1') v2')).
Proof.
  intros w q v1 v1' v2 v2' [H T] H1 H2. split; [apply T_offext; assumption|].
  apply (tvb_tr _ _ _ _ T); autorewrite with s5w s5i_extra s5i_offset; reflexivity.
Qed.

Lemma B_was : forall w q v v', icb w q -> v = v' ->
  icb (ubsan_halts.ZlibSpec.zmodel.InflateState.wset_s w (ubsan_halts.ZlibSpec.zmodel.InflateState.iset_was
    (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w) v)) (UB.Spec.PngModel.Inflate.qset_st q
    (UB.Spec.PngModel.Inflate.set_was (UB.Spec.PngModel.Inflate.q_st q) v')).
Proof.
  intros w q v v' [H T] Hv. split; [apply T_was; assumption|].
  apply (tvb_tr _ _ _ _ T); autorewrite with s5w s5i_was; reflexivity.
Qed.

Lemma B_back : forall w q v v', icb w q -> v = swrap32 v' ->
  icb (ubsan_halts.ZlibSpec.zmodel.InflateState.wset_s w (ubsan_halts.ZlibSpec.zmodel.InflateState.iset_back
    (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w) v)) (UB.Spec.PngModel.Inflate.qset_st q
    (UB.Spec.PngModel.Inflate.set_back (UB.Spec.PngModel.Inflate.q_st q) v')).
Proof.
  intros w q v v' [H T] Hv. split; [apply T_back; assumption|].
  apply (tvb_tr _ _ _ _ T); autorewrite with s5w s5i_back; reflexivity.
Qed.

Lemma B_addback : forall w q v, icb w q ->
  icb (ubsan_halts.ZlibSpec.zmodel.InflateState.wset_s w (ubsan_halts.ZlibSpec.zmodel.InflateState.iset_back
    (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w) (swrap32 (ubsan_halts.ZlibSpec.zmodel.InflateState.is_back
    (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w) + v))))
      (UB.Spec.PngModel.Inflate.qset_st q (UB.Spec.PngModel.Inflate.set_back (UB.Spec.PngModel.Inflate.q_st q)
        (UB.Spec.PngModel.Inflate.u_back (UB.Spec.PngModel.Inflate.s_cur (UB.Spec.PngModel.Inflate.q_st q)) + v))).
Proof.
  intros w q v [H T]. split; [apply T_addback; assumption|].
  apply (tvb_tr _ _ _ _ T); autorewrite with s5w s5i_back; reflexivity.
Qed.

Lemma B_br : forall w q b', icb w q -> brel (wbr w b') b' ->
  ZBitsIn.br_in b' = ZBitsIn.br_in (UB.Spec.PngModel.Inflate.q_br q) ->
  ZBitsIn.br_next b' + ZBitsIn.br_have b' = ZBitsIn.br_next (UB.Spec.PngModel.Inflate.q_br q) + ZBitsIn.br_have
    (UB.Spec.PngModel.Inflate.q_br q) ->
  bnx b' <= bnx (UB.Spec.PngModel.Inflate.q_br q) ->
  icb (wbr w b') (UB.Spec.PngModel.Inflate.qset_br q b').
Proof.
  intros w q b' [H T] Hb Hin Hsum Hbnx. split; [apply T_br; assumption|].
  apply (tvb_tr _ _ _ _ T); rewrite ?wbr_s; reflexivity.
Qed.

(** [bnx] along RT's reader functions. *)
Lemma nb_go_bnx : forall f n b b', UB.Spec.PngModel.Inflate.inf_nb_go f n b = UB.Spec.PngModel.Inflate.NBOk b' ->
  bnx b' = bnx b /\ ZBitsIn.br_in b' = ZBitsIn.br_in b.
Proof.
  induction f as [|f IH]; intros n b b' H; cbn [UB.Spec.PngModel.Inflate.inf_nb_go] in H.
  - destruct (ZBitsIn.br_bits b <? n); [discriminate|]. injection H as <-. split; reflexivity.
  - destruct (ZBitsIn.br_bits b <? n).
    + destruct (ZBitsIn.br_pullbyte b) as [b1|] eqn:Hp; [|discriminate].
      destruct (IH n b1 b' H) as [E1 E2].
      pose proof (ZBitsIn.br_pullbyte_step b b1 Hp) as (_ & Hn & Hbt & Hi).
      unfold bnx in *. split; [lia|congruence].
    + injection H as <-. split; reflexivity.
Qed.

Lemma nb_bnx : forall n b b', UB.Spec.PngModel.Inflate.inf_nb n b = UB.Spec.PngModel.Inflate.NBOk b' -> bnx b' = bnx b
  /\ ZBitsIn.br_in b' = ZBitsIn.br_in b.
Proof. intros n b b'. unfold UB.Spec.PngModel.Inflate.inf_nb. apply nb_go_bnx. Qed.

Lemma gfetch_bnx : forall f ix t cb b h b', gfetch f ix t cb b = UB.Spec.PngModel.Inflate.FetchOk h b' ->
  bnx b' = bnx b /\ ZBitsIn.br_in b' = ZBitsIn.br_in b.
Proof.
  induction f as [|f IH]; intros ix t cb b h b' H; cbn [gfetch] in H; [discriminate|].
  destruct (Z.leb _ _).
  - injection H as _ <-. split; reflexivity.
  - destruct (ZBitsIn.br_pullbyte b) as [b1|] eqn:Hp; [|discriminate].
    destruct (IH ix t cb b1 h b' H) as [E1 E2].
    pose proof (ZBitsIn.br_pullbyte_step b b1 Hp) as (_ & Hn & Hbt & Hi).
    unfold bnx in *. split; [lia|congruence].
Qed.

Lemma fetch_bnx : forall t nb b h b', UB.Spec.PngModel.Inflate.inf_fetch t nb b = UB.Spec.PngModel.Inflate.FetchOk h b'
  ->
  bnx b' = bnx b /\ ZBitsIn.br_in b' = ZBitsIn.br_in b.
Proof. intros t nb b h b'. unfold UB.Spec.PngModel.Inflate.inf_fetch. rewrite fetch_gfetch. apply gfetch_bnx. Qed.

Lemma fetch2_bnx : forall t lst b h b', UB.Spec.PngModel.Inflate.inf_fetch2 t lst b = UB.Spec.PngModel.Inflate.FetchOk h
  b' ->
  bnx b' = bnx b /\ ZBitsIn.br_in b' = ZBitsIn.br_in b.
Proof. intros t lst b h b'. unfold UB.Spec.PngModel.Inflate.inf_fetch2. rewrite fetch2_gfetch. apply gfetch_bnx. Qed.

Lemma drop_bnx : forall n b, bnx (ZBitsIn.br_dropbits n b) = bnx b - n.
Proof. intros n b. unfold bnx. cbn [ZBitsIn.br_dropbits ZBitsIn.br_bits ZBitsIn.br_next]. lia. Qed.

End RtBudS.
