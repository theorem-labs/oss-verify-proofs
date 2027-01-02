(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* U twin of                             (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(* P4 merged UB world (pc-inflate           ,                     ): live references to the other side's twins re-pointed. *)
(* BridgeW twin of                             (md5                                 ), pc-inflate           , I3a; module paths only *)
(** * Bridge.Infl.IArmTableKit — pair I9 (TABLE / LENLENS / CODELENS), the shared kit.

    - [rt_cbn]: reduces RT's setters and projections (RT records are small);
    - the [icore] update lemmas, one per S5 write the three arms make, each in the shape the
      S5 monad produces ([wset_s w (iset_X (w_s w) v)], [wbr w b], [wset_r w (irset_ret ..)]),
      paired with RT's write of the same value;
    - the S5 monad stepping equations ([abind_gs], [abind_us], ...);
    - [inflate_table_bnd]: on success the new table's root and sub-tables lie below [next]. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZlibSpec.zmodel.InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZlibSpec.zmodel.InflateArms.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.ZlibSpec.zmodel.InflateArmsU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZlibSpec.zmodel.Inftrees. From
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.BridgeM.ItZ.InftreesCoverage.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.BridgeM.ItZ.ItDefs Core.BridgeM.ItZ.ItGen
  Core.BridgeM.ItZ.ItSimPre Core.BridgeM.ItZ.ItSim2 Core.BridgeM.ItZ.ItTable.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Spec.PngModel.Base.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Spec.PngModel.ZBitsIn.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.Spec.PngModel.Inflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Spec.PngModel.Inftrees.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.BridgeM.IRelArr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeM.IRelInfl.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeM.IFuelInfl.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.BridgeM.S5IFields.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeW.Infl.IInv.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeW.Infl.IBits.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeW.Infl.ITree.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.ZlibSpec.zmodel.InflateArmsU.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

Ltac rt_cbn :=
  cbn [UB.Spec.PngModel.Inflate.q_st UB.Spec.PngModel.Inflate.q_z UB.Spec.PngModel.Inflate.q_br
    UB.Spec.PngModel.Inflate.q_ob UB.Spec.PngModel.Inflate.q_in UB.Spec.PngModel.Inflate.q_out
    UB.Spec.PngModel.Inflate.q_ret
       UB.Spec.PngModel.Inflate.qset_st UB.Spec.PngModel.Inflate.qset_br UB.Spec.PngModel.Inflate.qset_ret
         UB.Spec.PngModel.Inflate.qset_z UB.Spec.PngModel.Inflate.qmode UB.Spec.PngModel.Inflate.qbad
       UB.Spec.PngModel.Inflate.set_mode UB.Spec.PngModel.Inflate.set_lens UB.Spec.PngModel.Inflate.set_have
         UB.Spec.PngModel.Inflate.set_nlen UB.Spec.PngModel.Inflate.set_ndist UB.Spec.PngModel.Inflate.set_ncode
       UB.Spec.PngModel.Inflate.set_codes UB.Spec.PngModel.Inflate.set_next UB.Spec.PngModel.Inflate.set_lenbits
         UB.Spec.PngModel.Inflate.set_lencode UB.Spec.PngModel.Inflate.set_distcode
         UB.Spec.PngModel.Inflate.set_distbits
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
       UB.Spec.PngModel.Inflate.z_tin UB.Spec.PngModel.Inflate.z_tout UB.Spec.PngModel.Inflate.z_adler
         UB.Spec.PngModel.Inflate.z_dtype UB.Spec.PngModel.Inflate.z_msg UB.Spec.PngModel.Inflate.zset_msg
       UB.Spec.PngModel.Inflate.o_buf UB.Spec.PngModel.Inflate.o_put UB.Spec.PngModel.Inflate.o_left
         UB.Spec.PngModel.Inflate.cl_have UB.Spec.PngModel.Inflate.cl_lens UB.Spec.PngModel.Inflate.cl_br].

Ltac rt_cbn_in H :=
  cbn [UB.Spec.PngModel.Inflate.q_st UB.Spec.PngModel.Inflate.q_z UB.Spec.PngModel.Inflate.q_br
    UB.Spec.PngModel.Inflate.q_ob UB.Spec.PngModel.Inflate.q_in UB.Spec.PngModel.Inflate.q_out
    UB.Spec.PngModel.Inflate.q_ret
       UB.Spec.PngModel.Inflate.qset_st UB.Spec.PngModel.Inflate.qset_br UB.Spec.PngModel.Inflate.qset_ret
         UB.Spec.PngModel.Inflate.qset_z UB.Spec.PngModel.Inflate.qmode UB.Spec.PngModel.Inflate.qbad
       UB.Spec.PngModel.Inflate.set_mode UB.Spec.PngModel.Inflate.set_lens UB.Spec.PngModel.Inflate.set_have
         UB.Spec.PngModel.Inflate.set_nlen UB.Spec.PngModel.Inflate.set_ndist UB.Spec.PngModel.Inflate.set_ncode
       UB.Spec.PngModel.Inflate.set_codes UB.Spec.PngModel.Inflate.set_next UB.Spec.PngModel.Inflate.set_lenbits
         UB.Spec.PngModel.Inflate.set_lencode UB.Spec.PngModel.Inflate.set_distcode
         UB.Spec.PngModel.Inflate.set_distbits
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
       UB.Spec.PngModel.Inflate.z_tin UB.Spec.PngModel.Inflate.z_tout UB.Spec.PngModel.Inflate.z_adler
         UB.Spec.PngModel.Inflate.z_dtype UB.Spec.PngModel.Inflate.z_msg UB.Spec.PngModel.Inflate.zset_msg
       UB.Spec.PngModel.Inflate.o_buf UB.Spec.PngModel.Inflate.o_put UB.Spec.PngModel.Inflate.o_left
         UB.Spec.PngModel.Inflate.cl_have UB.Spec.PngModel.Inflate.cl_lens UB.Spec.PngModel.Inflate.cl_br] in H.

Ltac icore_unf_in H :=
  unfold icore, iw_rel, ist_core_rel, hdr_rel, win_rel, cur_rel, tab_rel, bld_rel, zstrm_rel in H;
  cbv zeta in H.
Ltac icore_unf :=
  unfold icore, iw_rel, ist_core_rel, hdr_rel, win_rel, cur_rel, tab_rel, bld_rel, zstrm_rel;
  cbv zeta.
Ltac split_hyps := repeat match goal with H : _ /\ _ |- _ => destruct H end.
Ltac split_goal := repeat match goal with |- _ /\ _ => split end.

(* ------------------------------------------------------------------------- *)
(* Accessors                                                                 *)
(* ------------------------------------------------------------------------- *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Lemma icore_iw : forall w q, icore w q -> iw_rel w q.
Proof. intros w q H. exact (proj1 H). Qed.

Lemma icore_hdr : forall w q, icore w q -> hdr_rel (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w)
  (UB.Spec.PngModel.Inflate.s_hdr (UB.Spec.PngModel.Inflate.q_st q)).
Proof. intros w q H. exact (proj1 (proj1 (proj1 H))). Qed.

Lemma icore_tab : forall w q, icore w q -> tab_rel (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w)
  (UB.Spec.PngModel.Inflate.s_tab (UB.Spec.PngModel.Inflate.q_st q)).
Proof. intros w q H. exact (proj1 (proj2 (proj2 (proj2 (proj1 (proj1 H)))))). Qed.

Lemma icore_bld : forall w q, icore w q -> bld_rel (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w)
  (UB.Spec.PngModel.Inflate.s_bld (UB.Spec.PngModel.Inflate.q_st q)).
Proof. intros w q H. exact (proj2 (proj2 (proj2 (proj2 (proj1 (proj1 H)))))). Qed.

Lemma icore_retok : forall w q, icore w q -> UB.Spec.PngModel.Inflate.q_ret q = Base.Z_OK.
Proof. intros w q H. exact (proj1 (proj2 H)). Qed.

Lemma icore_rng : forall w q, icore w q -> forall i, code_rng (UB.Spec.PngModel.Inflate.t_codes
  (UB.Spec.PngModel.Inflate.s_tab (UB.Spec.PngModel.Inflate.q_st q)) i).
Proof.
  intros w q H. unfold icore in H. cbv zeta in H.
  repeat match type of H with _ /\ (_ /\ (_ /\ _)) => apply proj2 in H end. exact (proj1 H).
Qed.

Lemma icore_b8 : forall w q, icore w q -> ZBitsIn.br_bits (UB.Spec.PngModel.Inflate.q_br q) <= 8 * ZBitsIn.br_next
  (UB.Spec.PngModel.Inflate.q_br q).
Proof.
  intros w q H. unfold icore, iw_rel in H. cbv zeta in H.
  destruct H as ((_ & _ & Hb & Hn & _) & _ & _ & _ & H8 & _). congruence.
Qed.

Lemma icore_mode : forall w q, icore w q -> ubsan_halts.ZlibSpec.zmodel.InflateState.is_mode
  (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w) = UB.Spec.PngModel.Inflate.m_val (UB.Spec.PngModel.Inflate.q_mode q).
Proof. intros w q H. exact (proj1 (icore_hdr w q H)). Qed.

Lemma icore_req : forall w q q', icore w q -> q = q' -> icore w q'.
Proof. intros w q q' H <-. exact H. Qed.

(* ------------------------------------------------------------------------- *)
(* The update lemmas                                                         *)
(* ------------------------------------------------------------------------- *)

(** What [icore] needs of a moved bit reader [b] (the old one is [b0]). *)
Definition brf (b0 b : ZBitsIn.BR) : Prop :=
  ZBitsIn.br_in b = ZBitsIn.br_in b0 /\ ZBitsIn.br_next b + ZBitsIn.br_have b = ZBitsIn.br_next b0 + ZBitsIn.br_have b0
  /\ 0 <= ZBitsIn.br_next b /\ 0 <= ZBitsIn.br_have b /\ 0 <= ZBitsIn.br_bits b <= 39
  /\ 0 <= ZBitsIn.br_hold b < 2 ^ ZBitsIn.br_bits b /\ ZBitsIn.br_bits b <= 8 * ZBitsIn.br_next b.

Lemma icore_br : forall w q b, icore w q -> brf (UB.Spec.PngModel.Inflate.q_br q) b -> icore (wbr w b)
  (UB.Spec.PngModel.Inflate.qset_br q b).
Proof.
  intros w q b H Hf. destruct Hf as (Hin & Hsum & Hn & Hv & Hbt & Hh & H8).
  icore_unf_in H. icore_unf.
  rewrite ?wbr_s, ?wbr_c, ?wbr_r. setbr_cbn. rt_cbn. split_hyps.
  rewrite Hin.
  split_goal; first [assumption | reflexivity | lia].
Qed.

(** In every update lemma the state S5 writes into is given separately ([s], [r]) with an
    equation to the current one, so the lemmas match a goal whatever form that state has. *)

Lemma icore_have : forall w q s vs vr, icore w q -> s = ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w -> vs = vr ->
  icore (ubsan_halts.ZlibSpec.zmodel.InflateState.wset_s w (ubsan_halts.ZlibSpec.zmodel.InflateState.iset_have s vs))
    (UB.Spec.PngModel.Inflate.qset_st q (UB.Spec.PngModel.Inflate.set_have (UB.Spec.PngModel.Inflate.q_st q) vr)).
Proof.
  intros w q s vs vr H -> <-. icore_unf_in H. icore_unf.
  autorewrite with s5w s5i_have. rt_cbn. split_hyps.
  split_goal; first [assumption | reflexivity].
Qed.

Lemma icore_lens : forall w q s L Lr, icore w q -> s = ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w ->
  arr_len L = NLENS -> arr_rel L Lr 0 NLENS ->
  icore (ubsan_halts.ZlibSpec.zmodel.InflateState.wset_s w (ubsan_halts.ZlibSpec.zmodel.InflateState.iset_lens s L))
    (UB.Spec.PngModel.Inflate.qset_st q (UB.Spec.PngModel.Inflate.set_lens (UB.Spec.PngModel.Inflate.q_st q) Lr)).
Proof.
  intros w q s L Lr H -> HL HR. icore_unf_in H. icore_unf.
  autorewrite with s5w s5i_lens. rt_cbn. split_hyps.
  split_goal; first [assumption | reflexivity].
Qed.

(** One [us] writing both [lens] and [have] (S5's [lens_repeat]). *)
Lemma icore_lens_have : forall w q s L Lr vs vr, icore w q -> s = ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w ->
  arr_len L = NLENS -> arr_rel L Lr 0 NLENS -> vs = vr ->
  icore (ubsan_halts.ZlibSpec.zmodel.InflateState.wset_s w (ubsan_halts.ZlibSpec.zmodel.InflateState.iset_have
    (ubsan_halts.ZlibSpec.zmodel.InflateState.iset_lens s L) vs))
        (UB.Spec.PngModel.Inflate.qset_st q (UB.Spec.PngModel.Inflate.set_lens (UB.Spec.PngModel.Inflate.set_have
          (UB.Spec.PngModel.Inflate.q_st q) vr) Lr)).
Proof.
  intros w q s L Lr vs vr H -> HL HR <-. icore_unf_in H. icore_unf.
  autorewrite with s5w s5i_have s5i_lens. rt_cbn. split_hyps.
  split_goal; first [assumption | reflexivity].
Qed.

Lemma icore_nlen : forall w q s vs vr, icore w q -> s = ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w -> vs = vr ->
  icore (ubsan_halts.ZlibSpec.zmodel.InflateState.wset_s w (ubsan_halts.ZlibSpec.zmodel.InflateState.iset_nlen s vs))
    (UB.Spec.PngModel.Inflate.qset_st q (UB.Spec.PngModel.Inflate.set_nlen (UB.Spec.PngModel.Inflate.q_st q) vr)).
Proof.
  intros w q s vs vr H -> <-. icore_unf_in H. icore_unf.
  autorewrite with s5w s5i_nlen. rt_cbn. split_hyps.
  split_goal; first [assumption | reflexivity].
Qed.

Lemma icore_ndist : forall w q s vs vr, icore w q -> s = ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w -> vs = vr ->
  icore (ubsan_halts.ZlibSpec.zmodel.InflateState.wset_s w (ubsan_halts.ZlibSpec.zmodel.InflateState.iset_ndist s vs))
    (UB.Spec.PngModel.Inflate.qset_st q (UB.Spec.PngModel.Inflate.set_ndist (UB.Spec.PngModel.Inflate.q_st q) vr)).
Proof.
  intros w q s vs vr H -> <-. icore_unf_in H. icore_unf.
  autorewrite with s5w s5i_ndist. rt_cbn. split_hyps.
  split_goal; first [assumption | reflexivity].
Qed.

Lemma icore_ncode : forall w q s vs vr, icore w q -> s = ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w -> vs = vr ->
  icore (ubsan_halts.ZlibSpec.zmodel.InflateState.wset_s w (ubsan_halts.ZlibSpec.zmodel.InflateState.iset_ncode s vs))
    (UB.Spec.PngModel.Inflate.qset_st q (UB.Spec.PngModel.Inflate.set_ncode (UB.Spec.PngModel.Inflate.q_st q) vr)).
Proof.
  intros w q s vs vr H -> <-. icore_unf_in H. icore_unf.
  autorewrite with s5w s5i_ncode. rt_cbn. split_hyps.
  split_goal; first [assumption | reflexivity].
Qed.

Lemma icore_setmode : forall w q s v m, icore w q -> s = ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w -> v =
  UB.Spec.PngModel.Inflate.m_val m ->
  ubsan_halts.ZlibSpec.zmodel.InflateState.is_mode (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w) <>
    ubsan_halts.ZlibSpec.zmodel.InflateState.HEAD ->
  icore (ubsan_halts.ZlibSpec.zmodel.InflateState.wset_s w (ubsan_halts.ZlibSpec.zmodel.InflateState.iset_mode s v))
    (UB.Spec.PngModel.Inflate.qmode q m).
Proof.
  intros w q s v m H -> -> Hm. icore_unf_in H. icore_unf.
  autorewrite with s5w s5i_mode. rt_cbn. split_hyps.
  split_goal; first [assumption | reflexivity | intros _; auto].
Qed.

Lemma icore_ret : forall w q r v, icore w q -> r = ubsan_halts.ZlibSpec.zmodel.InflateState.w_r w -> v = 0 ->
  icore (ubsan_halts.ZlibSpec.zmodel.InflateState.wset_r w (ubsan_halts.ZlibSpec.zmodel.InflateState.irset_ret r v))
    (UB.Spec.PngModel.Inflate.qset_ret q 0).
Proof.
  intros w q r v H -> ->. icore_unf_in H. icore_unf.
  autorewrite with s5w s5ir_ret. rt_cbn. split_hyps.
  split_goal; first [assumption | reflexivity].
Qed.

(** A literal/length or code-length table write ([lencode], [lenbits]). *)
Lemma icore_ltbl : forall w q s tbl tc k nx lb wk, icore w q -> s = ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w ->
  arr_len tbl = ENOUGH -> tbl_rel tbl tc 0 ENOUGH -> (forall i, code_rng (tc i)) ->
  arr_len wk = NWORK ->
  icore (ubsan_halts.ZlibSpec.zmodel.InflateState.wset_s w (ubsan_halts.ZlibSpec.zmodel.InflateState.iset_work
    (ubsan_halts.ZlibSpec.zmodel.InflateState.iset_lenbits (ubsan_halts.ZlibSpec.zmodel.InflateState.iset_next
           (ubsan_halts.ZlibSpec.zmodel.InflateState.iset_lencode (ubsan_halts.ZlibSpec.zmodel.InflateState.iset_codes s
             tbl) (ubsan_halts.ZlibSpec.zmodel.InflateState.CDyn k)) nx) lb) wk))
        (UB.Spec.PngModel.Inflate.qset_st q (UB.Spec.PngModel.Inflate.set_codes (UB.Spec.PngModel.Inflate.set_next
          (UB.Spec.PngModel.Inflate.set_lenbits
           (UB.Spec.PngModel.Inflate.set_lencode (UB.Spec.PngModel.Inflate.q_st q) (UB.Spec.PngModel.Inflate.TRcodes k))
             lb) nx) tc)).
Proof.
  intros w q s tbl tc k nx lb wk H -> Hl Hr Hg Hwl. icore_unf_in H. icore_unf.
  autorewrite with s5w s5i_work s5i_lenbits s5i_next s5i_lencode s5i_codes. rt_cbn. split_hyps.
  split_goal; first [assumption | reflexivity | exact eq_refl].
Qed.

(** A distance table write ([distcode], [distbits]). *)
Lemma icore_dtbl : forall w q s tbl tc k nx db wk, icore w q -> s = ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w ->
  arr_len tbl = ENOUGH -> tbl_rel tbl tc 0 ENOUGH -> (forall i, code_rng (tc i)) ->
  arr_len wk = NWORK ->
  icore (ubsan_halts.ZlibSpec.zmodel.InflateState.wset_s w (ubsan_halts.ZlibSpec.zmodel.InflateState.iset_work
    (ubsan_halts.ZlibSpec.zmodel.InflateState.iset_distbits (ubsan_halts.ZlibSpec.zmodel.InflateState.iset_next
           (ubsan_halts.ZlibSpec.zmodel.InflateState.iset_distcode (ubsan_halts.ZlibSpec.zmodel.InflateState.iset_codes
             s tbl) (ubsan_halts.ZlibSpec.zmodel.InflateState.CDyn k)) nx) db) wk))
        (UB.Spec.PngModel.Inflate.qset_st q (UB.Spec.PngModel.Inflate.set_codes (UB.Spec.PngModel.Inflate.set_next
          (UB.Spec.PngModel.Inflate.set_distbits
           (UB.Spec.PngModel.Inflate.set_distcode (UB.Spec.PngModel.Inflate.q_st q) (UB.Spec.PngModel.Inflate.TRcodes
             k)) db) nx) tc)).
Proof.
  intros w q s tbl tc k nx db wk H -> Hl Hr Hg Hwl. icore_unf_in H. icore_unf.
  autorewrite with s5w s5i_work s5i_distbits s5i_next s5i_distcode s5i_codes. rt_cbn. split_hyps.
  split_goal; first [assumption | reflexivity | exact eq_refl].
Qed.


(* ------------------------------------------------------------------------- *)
(* S5 monad stepping                                                         *)
(* ------------------------------------------------------------------------- *)

Lemma abind_gs : forall {A B} (g : ubsan_halts.ZlibSpec.zmodel.InflateState.inflate_state -> A) (f : A ->
  ubsan_halts.ZlibSpec.zmodel.InflateState.AM B) w,
  ubsan_halts.ZlibSpec.zmodel.InflateState.abind (ubsan_halts.ZlibSpec.zmodel.InflateState.gs g) f w = f (g
    (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w)) w.
Proof. reflexivity. Qed.

Lemma abind_us : forall {B} g (f : unit -> ubsan_halts.ZlibSpec.zmodel.InflateState.AM B) w,
  ubsan_halts.ZlibSpec.zmodel.InflateState.abind (ubsan_halts.ZlibSpec.zmodel.InflateState.us g) f w = f tt
    (ubsan_halts.ZlibSpec.zmodel.InflateState.wset_s w (g (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w))).
Proof. reflexivity. Qed.

Lemma abind_ur : forall {B} g (f : unit -> ubsan_halts.ZlibSpec.zmodel.InflateState.AM B) w,
  ubsan_halts.ZlibSpec.zmodel.InflateState.abind (ubsan_halts.ZlibSpec.zmodel.InflateState.ur g) f w = f tt
    (ubsan_halts.ZlibSpec.zmodel.InflateState.wset_r w (g (ubsan_halts.ZlibSpec.zmodel.InflateState.w_r w))).
Proof. reflexivity. Qed.

Lemma abind_setmode : forall {B} m (f : unit -> ubsan_halts.ZlibSpec.zmodel.InflateState.AM B) w,
  ubsan_halts.ZlibSpec.zmodel.InflateState.abind (ubsan_halts.ZlibSpec.zmodel.InflateArms.set_mode m) f w = f tt
    (ubsan_halts.ZlibSpec.zmodel.InflateState.wset_s w (ubsan_halts.ZlibSpec.zmodel.InflateState.iset_mode
    (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w) m)).
Proof. reflexivity. Qed.

Lemma abind_setlens : forall {B} i v (f : unit -> ubsan_halts.ZlibSpec.zmodel.InflateState.AM B) w,
  ubsan_halts.ZlibSpec.zmodel.InflateState.abind (InflateArmsU.set_lens i v) f w
  = f tt (ubsan_halts.ZlibSpec.zmodel.InflateState.wset_s w (ubsan_halts.ZlibSpec.zmodel.InflateState.iset_lens
    (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w) (arr_set (ubsan_halts.ZlibSpec.zmodel.InflateState.is_lens
    (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w)) i (wrap16 v)))).
Proof. reflexivity. Qed.

Lemma aret_eq : forall {A} (a : A) w, ubsan_halts.ZlibSpec.zmodel.InflateState.aret a w =
  ubsan_halts.ZlibSpec.zmodel.InflateState.ARun a w.
Proof. reflexivity. Qed.

Lemma setmode_eq : forall m w, ubsan_halts.ZlibSpec.zmodel.InflateArms.set_mode m w =
  ubsan_halts.ZlibSpec.zmodel.InflateState.ARun tt (ubsan_halts.ZlibSpec.zmodel.InflateState.wset_s w
  (ubsan_halts.ZlibSpec.zmodel.InflateState.iset_mode (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w) m)).
Proof. reflexivity. Qed.

(* ------------------------------------------------------------------------- *)
(* step_ok on the excluded outcomes                                          *)
(* ------------------------------------------------------------------------- *)

Lemma step_ok_bad : forall sr q', UB.Spec.PngModel.Inflate.q_mode q' = UB.Spec.PngModel.Inflate.M_BAD -> step_ok sr
  (UB.Spec.PngModel.Inflate.InfCont q').
Proof. intros sr q' H. unfold step_ok. intros C. contradiction. Qed.

Lemma step_ok_leave : forall sr q', UB.Spec.PngModel.Inflate.q_ret q' = Base.Z_OK -> step_ok sr
  (UB.Spec.PngModel.Inflate.InfLeave q').
Proof.
  intros sr q' H. unfold step_ok. rewrite H. unfold Base.Z_OK, Base.Z_STREAM_END. intros C. discriminate.
Qed.

Lemma qbad_mode : forall q m, UB.Spec.PngModel.Inflate.q_mode (UB.Spec.PngModel.Inflate.qbad q m) =
  UB.Spec.PngModel.Inflate.M_BAD.
Proof. reflexivity. Qed.

(* ------------------------------------------------------------------------- *)
(* The bit reader                                                            *)
(* ------------------------------------------------------------------------- *)

(** [bits <= 8 * next] (every accumulated bit was read from consumed input). *)
Lemma nb_go_b8 : forall f n b b', UB.Spec.PngModel.Inflate.inf_nb_go f n b = UB.Spec.PngModel.Inflate.NBOk b' ->
  ZBitsIn.br_bits b <= 8 * ZBitsIn.br_next b -> ZBitsIn.br_bits b' <= 8 * ZBitsIn.br_next b'.
Proof.
  induction f as [|f IH]; intros n b b' Hf H8; cbn [UB.Spec.PngModel.Inflate.inf_nb_go] in Hf.
  - destruct (Z.ltb (ZBitsIn.br_bits b) n); [discriminate|]. injection Hf as <-. exact H8.
  - destruct (Z.ltb (ZBitsIn.br_bits b) n).
    + destruct (ZBitsIn.br_pullbyte b) as [b1|] eqn:Hp; [|discriminate].
      pose proof (ZBitsIn.br_pullbyte_step b b1 Hp) as (_ & Hn1 & Hb1 & _).
      apply (IH n b1 b' Hf). lia.
    + injection Hf as <-. exact H8.
Qed.

Lemma nb_b8 : forall n b b', UB.Spec.PngModel.Inflate.inf_nb n b = UB.Spec.PngModel.Inflate.NBOk b' ->
  ZBitsIn.br_bits b <= 8 * ZBitsIn.br_next b -> ZBitsIn.br_bits b' <= 8 * ZBitsIn.br_next b'.
Proof. intros n b b'. unfold UB.Spec.PngModel.Inflate.inf_nb. apply nb_go_b8. Qed.

Lemma gfetch_b8 : forall f ix t cb b h b', gfetch f ix t cb b = UB.Spec.PngModel.Inflate.FetchOk h b' ->
  ZBitsIn.br_bits b <= 8 * ZBitsIn.br_next b -> ZBitsIn.br_bits b' <= 8 * ZBitsIn.br_next b'.
Proof.
  induction f as [|f IH]; intros ix t cb b h b' Hf H8; cbn [gfetch] in Hf; [discriminate|].
  destruct (Z.leb _ _).
  - injection Hf as _ <-. exact H8.
  - destruct (ZBitsIn.br_pullbyte b) as [b1|] eqn:Hp; [|discriminate].
    pose proof (ZBitsIn.br_pullbyte_step b b1 Hp) as (_ & Hn1 & Hb1 & _).
    apply (IH ix t cb b1 h b' Hf). lia.
Qed.

Lemma fetch_b8 : forall t nb b h b', UB.Spec.PngModel.Inflate.inf_fetch t nb b = UB.Spec.PngModel.Inflate.FetchOk h b'
  ->
  ZBitsIn.br_bits b <= 8 * ZBitsIn.br_next b -> ZBitsIn.br_bits b' <= 8 * ZBitsIn.br_next b'.
Proof. intros t nb b h b'. unfold UB.Spec.PngModel.Inflate.inf_fetch. rewrite fetch_gfetch. apply gfetch_b8. Qed.

(** [brf] from a macro's conclusion. *)
Lemma brf_intro : forall w b0 b, brel (wbr w b) b ->
  ZBitsIn.br_in b = ZBitsIn.br_in b0 -> ZBitsIn.br_next b + ZBitsIn.br_have b = ZBitsIn.br_next b0 + ZBitsIn.br_have b0
    ->
  ZBitsIn.br_bits b <= 8 * ZBitsIn.br_next b -> brf b0 b.
Proof.
  intros w b0 b Hb Hin Hsum H8.
  destruct Hb as (_ & _ & _ & _ & Hn0 & Hv0 & _ & Hbt & Hh & _).
  rewrite wbr_r in Hn0, Hv0, Hbt, Hh. setbr_cbn.
  cbn [setbr ubsan_halts.ZlibSpec.zmodel.InflateState.ir_next ubsan_halts.ZlibSpec.zmodel.InflateState.ir_have
    ubsan_halts.ZlibSpec.zmodel.InflateState.ir_bits ubsan_halts.ZlibSpec.zmodel.InflateState.ir_hold] in Hn0, Hv0, Hbt,
    Hh.
  unfold brf. repeat split; assumption || lia.
Qed.

Lemma brf_drop : forall w b n, brel (wbr w (ZBitsIn.br_dropbits n b)) (ZBitsIn.br_dropbits n b) ->
  0 <= n -> ZBitsIn.br_bits b <= 8 * ZBitsIn.br_next b -> brf b (ZBitsIn.br_dropbits n b).
Proof.
  intros w b n Hb Hn H8. apply (brf_intro w); cbn [ZBitsIn.br_dropbits ZBitsIn.br_in ZBitsIn.br_next ZBitsIn.br_have
    ZBitsIn.br_bits];
    [exact Hb | reflexivity | reflexivity | lia].
Qed.

(* ------------------------------------------------------------------------- *)
(* CODELENS's state                                                          *)
(* ------------------------------------------------------------------------- *)

(** RT's [put_cl] inside [inf_CODELENS] (also LENLENS's partial state). *)
Definition put_cl (q : UB.Spec.PngModel.Inflate.InfSt) (s : UB.Spec.PngModel.Inflate.ClSt) :
  UB.Spec.PngModel.Inflate.InfSt :=
  UB.Spec.PngModel.Inflate.qset_br (UB.Spec.PngModel.Inflate.qset_st q (UB.Spec.PngModel.Inflate.set_lens
    (UB.Spec.PngModel.Inflate.set_have (UB.Spec.PngModel.Inflate.q_st q) (UB.Spec.PngModel.Inflate.cl_have s))
    (UB.Spec.PngModel.Inflate.cl_lens s)))
             (UB.Spec.PngModel.Inflate.cl_br s).

Lemma put_cl_id : forall q,
  put_cl q (UB.Spec.PngModel.Inflate.mkClSt (UB.Spec.PngModel.Inflate.b_have (UB.Spec.PngModel.Inflate.s_bld
    (UB.Spec.PngModel.Inflate.q_st q))) (UB.Spec.PngModel.Inflate.b_lens (UB.Spec.PngModel.Inflate.s_bld
    (UB.Spec.PngModel.Inflate.q_st q))) (UB.Spec.PngModel.Inflate.q_br q)) = q.
Proof. intros [[h w c t [nc nl nd hv ls wk] ho bi] z b o i ou r]. reflexivity. Qed.

Lemma code_at_eq : forall s1 s2 p, ubsan_halts.ZlibSpec.zmodel.InflateState.is_codes s1 =
  ubsan_halts.ZlibSpec.zmodel.InflateState.is_codes s2 -> ubsan_halts.ZlibSpec.zmodel.InflateState.code_at s1 p =
  ubsan_halts.ZlibSpec.zmodel.InflateState.code_at s2 p.
Proof. intros s1 s2 p E. unfold ubsan_halts.ZlibSpec.zmodel.InflateState.code_at. rewrite E. reflexivity. Qed.

(* ------------------------------------------------------------------------- *)
(* [order]                                                                   *)
(* ------------------------------------------------------------------------- *)

Lemma order_get : forall h, 0 <= h < 19 ->
  arr_get ubsan_halts.ZlibSpec.zmodel.InflateState.order_a h = UB.Spec.PngModel.Inflate.inf_order h /\ 0 <=
    UB.Spec.PngModel.Inflate.inf_order h < 19.
Proof.
  intros h Hh.
  assert (B : forallb (fun k => (arr_get ubsan_halts.ZlibSpec.zmodel.InflateState.order_a (Z.of_nat k) =?
    UB.Spec.PngModel.Inflate.inf_order (Z.of_nat k))
                                && (0 <=? UB.Spec.PngModel.Inflate.inf_order (Z.of_nat k)) &&
                                  (UB.Spec.PngModel.Inflate.inf_order (Z.of_nat k) <? 19))
                      (seq 0 19) = true) by (vm_compute; reflexivity).
  rewrite forallb_forall in B. specialize (B (Z.to_nat h) ltac:(apply in_seq; lia)).
  rewrite Z2Nat.id in B by lia.
  apply andb_prop in B as [B B3]. apply andb_prop in B as [B1 B2].
  apply Z.eqb_eq in B1. apply Z.leb_le in B2. apply Z.ltb_lt in B3. auto.
Qed.

Lemma order_cover : forall i, 0 <= i < 19 -> exists j, 0 <= j < 19 /\ UB.Spec.PngModel.Inflate.inf_order j = i.
Proof.
  intros i Hi.
  assert (B : forallb (fun i => existsb (fun j => UB.Spec.PngModel.Inflate.inf_order (Z.of_nat j) =? Z.of_nat i) (seq 0
    19))
                      (seq 0 19) = true) by (vm_compute; reflexivity).
  rewrite forallb_forall in B. specialize (B (Z.to_nat i) ltac:(apply in_seq; lia)).
  apply existsb_exists in B as [j [Hj Hq]]. apply in_seq in Hj. apply Z.eqb_eq in Hq.
  exists (Z.of_nat j). split; [lia|]. rewrite Hq. lia.
Qed.

(* ------------------------------------------------------------------------- *)
(* Where a new table lives                                                   *)
(* ------------------------------------------------------------------------- *)

(** Every index a decode reads from a table lies below [U]. *)
Definition tbnd (f : Z -> Z) (root : Z) (k : tkind) (U : Z) : Prop :=
  2 ^ root <= U /\
  forall x, 0 <= x < 2 ^ root -> tsub k (ubsan_halts.ZlibSpec.zmodel.InflateState.code_op (f x)) = true ->
    ubsan_halts.ZlibSpec.zmodel.InflateState.code_val (f x) + 2 ^ ubsan_halts.ZlibSpec.zmodel.InflateState.code_op (f x)
      <= U.

Lemma inflate_table_bnd : forall ty lens ofs codes tbl table bits work,
  0 <= codes <= ty_max ty ->
  (forall i, ofs <= i < ofs + codes -> 0 <= arr_get lens i <= 15) ->
  (ty = ubsan_halts.ZlibSpec.zmodel.InflateState.CODES -> forall i, ofs <= i < ofs + codes -> arr_get lens i <= 7) ->
  arr_len tbl = ENOUGH -> 0 <= table -> table + ItZ.InftreesCoverage.it_room ty <= ENOUGH ->
  arr_len work = NWORK -> 1 <= bits <= 15 -> (ty = ubsan_halts.ZlibSpec.zmodel.InflateState.CODES -> 7 <= bits) ->
  let '(ret, tbl', next, bits', work') := ubsan_halts.ZlibSpec.zmodel.Inftrees.inflate_table ty lens ofs codes tbl table
    bits work in
  ret = 0 -> table + 2 ^ bits' <= next
             /\ tbnd (fun x => arr_get tbl' (table + x)) bits' (ty_kind ty) (next - table).
Proof.
  intros ty lens ofs codes tbl table bits work Hc HL H7 Hlen Ht0 Htr Hw Hbits Hb7.
  assert (HC19 : ty = ubsan_halts.ZlibSpec.zmodel.InflateState.CODES -> codes <= 19) by (intros ->; cbn [ty_max] in Hc;
    lia).
  assert (Hcodes : 0 <= codes <= 288) by (destruct ty; cbn [ty_max] in Hc; lia).
  assert (Hwk : codes <= arr_len work) by (rewrite Hw; unfold NWORK; lia).
  pose proof (ItSim2.inflate_table_abs ty lens ofs codes (ItDefs.lens_list lens ofs codes)
                (ItDefs.wl_of (ItDefs.lens_list lens ofs codes)) table bits Hcodes HL eq_refl eq_refl HC19 Hbits
                tbl work Hwk) as R1.
  assert (Hok : ItTable.ty_ok ty (ItDefs.lens_list lens ofs codes) bits).
  { assert (ENC : ItDefs.NC (ItDefs.lens_list lens ofs codes) = codes) by (apply ItSimPre.NC_lens; lia).
    destruct ty; cbn [ItTable.ty_ok]; rewrite ENC; cbn [ty_max] in Hc; try lia.
    split; [lia|]. split; [apply Hb7; reflexivity|].
    unfold ItDefs.lens_list. apply Forall_forall. intros l Hl. apply in_map_iff in Hl as [n [<- Hn]].
    apply in_seq in Hn. apply (H7 eq_refl). lia. }
  pose proof (ItTable.it_abs_props (ItDefs.wl_of (ItDefs.lens_list lens ofs codes)) (ItDefs.lens_list lens ofs codes)
                table bits (ItSimPre.Hll lens ofs codes _ _ Hcodes HL eq_refl eq_refl) eq_refl Hbits ty Hok) as PR.
  rewrite R1. clear R1.
  destruct (ItDefs.it_abs (ItDefs.wl_of (ItDefs.lens_list lens ofs codes)) (ItDefs.lens_list lens ofs codes) ty table bits)
    as [[[[ret ws] toff] bits'] ww].
  cbn beta iota in PR |- *.
  intros H0. destruct (PR H0) as [P1 [P2 [P3 [P4 P5]]]].
  split; [lia|]. split; [lia|].
  intros x Hx T.
  assert (Hin : In (table + x) (map fst ws)) by (apply P4; lia).
  assert (Hr : 0 <= table + x < arr_len tbl) by lia.
  pose proof (ItGen.applyw_all (fun i v => ItZ.InftreesCoverage.entry_shape ty bits' (toff - table) (i - table) v)
                ws tbl (table + x) P5 Hin Hr) as P.
  cbv beta in P. replace (table + x - table) with x in P by lia.
  destruct (shape_root ty bits' (toff - table) x _ P1 Hx P) as [_ [_ R3]].
  destruct (R3 T) as [_ [_ [_ [_ L5]]]]. exact L5.
Qed.

(** A table view survives any change outside the indices it reads. *)
Lemma tview_transport : forall f g f' g' root k U,
  tview f g root k -> tbnd f root k U ->
  (forall x, 0 <= x < U -> f' x = f x /\ g' x = g x) ->
  tview f' g' root k.
Proof.
  intros f g f' g' root k U [Hr Htv] [HU Hb] Heq. split; [exact Hr|].
  intros x Hx.
  assert (Hp : 0 < 2 ^ root) by (apply Z.pow_pos_nonneg; lia).
  destruct (Heq x ltac:(lia)) as [Ef Eg]. rewrite Ef, Eg.
  destruct (Htv x Hx) as (A1 & A2 & A3 & A4 & A5).
  split; [exact A1|]. split; [exact A2|]. split; [exact A3|]. split; [exact A4|].
  intros T. destruct (A5 T) as (B1 & B2 & B3 & B4). split; [exact B1|]. split; [exact B2|].
  split; [exact B3|].
  intros y Hy. cbv zeta.
  pose proof (Hb x Hx T) as Hlt.
  assert (Hv0 : 0 <= ubsan_halts.ZlibSpec.zmodel.InflateState.code_val (f x)) by (unfold
    ubsan_halts.ZlibSpec.zmodel.InflateState.code_val; apply Z.land_nonneg; right; lia).
  destruct (Heq (ubsan_halts.ZlibSpec.zmodel.InflateState.code_val (f x) + y) ltac:(lia)) as [Ef2 Eg2]. rewrite Ef2,
    Eg2. exact (B4 y Hy).
Qed.

(* ------------------------------------------------------------------------- *)
(* More monad stepping                                                       *)
(* ------------------------------------------------------------------------- *)

End RtBudS.
Global Hint Rewrite wbr_s wbr_c wbr_r : s5wbr.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Lemma abind_assoc : forall {A B C} (m : ubsan_halts.ZlibSpec.zmodel.InflateState.AM A) (f : A ->
  ubsan_halts.ZlibSpec.zmodel.InflateState.AM B) (k : B -> ubsan_halts.ZlibSpec.zmodel.InflateState.AM C) w,
  ubsan_halts.ZlibSpec.zmodel.InflateState.abind (ubsan_halts.ZlibSpec.zmodel.InflateState.abind m f) k w =
    ubsan_halts.ZlibSpec.zmodel.InflateState.abind m (fun a => ubsan_halts.ZlibSpec.zmodel.InflateState.abind (f a) k)
    w.
Proof. intros. unfold ubsan_halts.ZlibSpec.zmodel.InflateState.abind. destruct (m w); reflexivity. Qed.

Lemma abind_aret : forall {A B} (a : A) (k : A -> ubsan_halts.ZlibSpec.zmodel.InflateState.AM B) w,
  ubsan_halts.ZlibSpec.zmodel.InflateState.abind (ubsan_halts.ZlibSpec.zmodel.InflateState.aret a) k w = k a w.
Proof. reflexivity. Qed.

(* ------------------------------------------------------------------------- *)
(* S5's [lens_repeat]                                                        *)
(* ------------------------------------------------------------------------- *)

Definition rep_step (len : Z) : arr * Z * Z -> bool * (arr * Z * Z) :=
  fun st : arr * Z * Z => let '(lens, have, copy) := st in
    if negb (copy =? 0) then (true, (arr_set lens have (wrap16 len), wrap32 (have + 1), wrap32 (copy - 1)))
    else (false, (lens, have, copy)).

Lemma lens_repeat_eq : forall copy len w,
  InflateArmsU.lens_repeat copy len w =
  ubsan_halts.ZlibSpec.zmodel.InflateState.ARun tt (ubsan_halts.ZlibSpec.zmodel.InflateState.wset_s w (let '(lens, have,
    _) :=
                             loopZ copy (rep_step len) (ubsan_halts.ZlibSpec.zmodel.InflateState.is_lens
                               (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w),
                               ubsan_halts.ZlibSpec.zmodel.InflateState.is_have
                               (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w), copy) in
                           ubsan_halts.ZlibSpec.zmodel.InflateState.iset_have
                             (ubsan_halts.ZlibSpec.zmodel.InflateState.iset_lens
                             (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w) lens) have)).
Proof. reflexivity. Qed.

(** The tuple is a separate argument [st] with an equation: S5's first tuple has an [arr]
    component and the ones [rep_step] builds a [parr Z] one (convertible, not equal). *)
Lemma rep_loop_nat : forall n (L : arr) Lr h len st, st = (L, h, Z.of_nat n) ->
  0 <= h -> h + Z.of_nat n <= NLENS -> arr_len L = NLENS ->
  arr_rel L Lr 0 NLENS -> 0 <= len < 65536 ->
  exists L' : arr, loopZ (Z.of_nat n) (rep_step len) st = (L', h + Z.of_nat n, 0)
             /\ arr_len L' = NLENS /\ arr_rel L' (UB.Spec.PngModel.Inflate.zfill n Lr h len) 0 NLENS.
Proof.
  induction n as [|n IH]; intros L Lr h len st -> Hh Hn HL HR Hlen.
  - exists L. rewrite loopZ_le0 by lia. cbn [UB.Spec.PngModel.Inflate.zfill]. rewrite Z.add_0_r. auto.
  - rewrite loopZ_step by lia. unfold rep_step at 1.
    assert (E1 : negb (Z.of_nat (S n) =? 0) = true) by (apply negb_true_iff, Z.eqb_neq; lia).
    rewrite E1. cbv iota.
    rewrite (wrap16_id len) by (change (2 ^ 16) with 65536; lia).
    rewrite ?(wrap32_id (h + 1)) by (unfold NLENS in Hn; lia).
    rewrite ?(wrap32_id (Z.of_nat (S n) - 1)) by (unfold NLENS in Hn; lia).
    replace (Z.of_nat (S n) - 1) with (Z.of_nat n) by lia.
    match goal with |- exists _, loopZ (Z.of_nat n) (rep_step len) ?st' = _ /\ _ =>
      destruct (IH (arr_set L h len) (Base.zset Lr h len) (h + 1) len st' eq_refl ltac:(lia) ltac:(lia)
                   ltac:(rewrite arr_len_set; exact HL)
                   ltac:(apply arr_rel_set; [exact HR | rewrite HL; intros; lia]) Hlen) as (L' & E & HL' & HR')
    end.
    exists L'. rewrite E. split; [f_equal; f_equal; lia|]. split; [exact HL'|].
    cbn [UB.Spec.PngModel.Inflate.zfill]. exact HR'.
Qed.

Lemma rep_loop : forall cp (L : arr) Lr h len st, st = (L, h, cp) ->
  0 <= cp -> 0 <= h -> h + cp <= NLENS -> arr_len L = NLENS ->
  arr_rel L Lr 0 NLENS -> 0 <= len < 65536 ->
  exists L' : arr, loopZ cp (rep_step len) st = (L', h + cp, 0)
             /\ arr_len L' = NLENS /\ arr_rel L' (UB.Spec.PngModel.Inflate.zfill (Z.to_nat cp) Lr h len) 0 NLENS.
Proof.
  intros cp L Lr h len st Hst Hc Hh Hn HL HR Hlen.
  destruct (rep_loop_nat (Z.to_nat cp) L Lr h len st ltac:(rewrite Z2Nat.id by lia; exact Hst)
              Hh ltac:(lia) HL HR Hlen) as (L' & E & H1 & H2).
  rewrite Z2Nat.id in E by lia. exists L'. auto.
Qed.

End RtBudS.
