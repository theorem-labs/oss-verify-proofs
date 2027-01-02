(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* U twin of                        (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(* P4 merged UB world (pc-inflate           ,                     ): live references to the other side's twins re-pointed. *)
(*                           (round B of the 1.4 top, TrArms road (A),           s1): rt14 REPLACE; this bridge file
   is stated against RT's 1.4 flavour (Spec.PngModel.Inflate14 via BridgeM.IRelInfl14), carried from            's
   Bridge/Infl 1.4 text by the BridgeM / BridgeW module-path map (                         ) or a 3-way merge
   (                        ) where the twin had diverged. *)
(* BridgeW twin of                        (md5                                 ), pc-inflate           , I3a; module paths only *)
(** * Bridge.Infl.IArmLen — pair I10 of         , the decode arms: LEN_, LEN, LENEXT, DIST,
    DISTEXT.

    LEN takes the fast path ([UB.BridgeW.Infl.IFast.inflate_fast_sim]) when 6 input bytes and 258 output
    slots are available, otherwise decodes one literal/length ([UB.BridgeW.Infl.IBits.decode1_sim] /
    [decode2_sim]) and falls through LENEXT, DIST, DISTEXT into MATCH
    ([UB.BridgeW.Infl.IArmLit.arm_MATCH_ok]).

    The decode is [UB.BridgeW.Infl.IArmLenDec.dseq_sim] (shared with DIST), the fallthrough arms are in
    [IArmLenExt], the state moves in [IArmLitKit]. *)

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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeM.IRelInfl14.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.BridgeM.S5IFields.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeW.Infl.IInv.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeW.Infl.IBits.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeW.Infl.IFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeW.Infl.IArmLit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeW.Infl.IArmLitKit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeW.Infl.IArmLenDec.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeW.Infl.IArmLenExt.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.ZlibSpec.zmodel.InflateArmsU.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

(** LEN, restated with the decode as [dseq] ([reflexivity] checks the restatement). *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Definition len_tail (here : Z) : ubsan_halts.ZlibSpec.zmodel.InflateState.AM unit :=
  ubsan_halts.ZlibSpec.zmodel.InflateState.abind (ubsan_halts.ZlibSpec.zmodel.InflateState.us (fun s =>
    ubsan_halts.ZlibSpec.zmodel.InflateState.iset_length s (ubsan_halts.ZlibSpec.zmodel.InflateState.code_val here)))
    (fun _ =>
  if ubsan_halts.ZlibSpec.zmodel.InflateState.code_op here =? 0 then ubsan_halts.ZlibSpec.zmodel.InflateArms.set_mode
    ubsan_halts.ZlibSpec.zmodel.InflateState.LIT
  else if negb (Z.land (ubsan_halts.ZlibSpec.zmodel.InflateState.code_op here) 32 =? 0) then
    ubsan_halts.ZlibSpec.zmodel.InflateState.abind (InflateArmsU.set_back
      ubsan_halts.ZlibSpec.zmodel.InflateState.ivar_ref (-1)) (fun _ => ubsan_halts.ZlibSpec.zmodel.InflateArms.set_mode
      ubsan_halts.ZlibSpec.zmodel.InflateState.TYPE)
  else if negb (Z.land (ubsan_halts.ZlibSpec.zmodel.InflateState.code_op here) 64 =? 0) then
    ubsan_halts.ZlibSpec.zmodel.InflateArms.go_bad MSG_invalid_literal_length_code
  else ubsan_halts.ZlibSpec.zmodel.InflateState.abind (ubsan_halts.ZlibSpec.zmodel.InflateState.us (fun s =>
    ubsan_halts.ZlibSpec.zmodel.InflateState.iset_extra s (Z.land (ubsan_halts.ZlibSpec.zmodel.InflateState.code_op
    here) 15))) (fun _ =>
       ubsan_halts.ZlibSpec.zmodel.InflateState.abind (ubsan_halts.ZlibSpec.zmodel.InflateArms.set_mode
         ubsan_halts.ZlibSpec.zmodel.InflateState.LENEXT) (fun _ => InflateArmsU.arm_LENEXT
         ubsan_halts.ZlibSpec.zmodel.InflateState.ivar_ref))).

Definition len_fast : ubsan_halts.ZlibSpec.zmodel.InflateState.AM unit :=
  ubsan_halts.ZlibSpec.zmodel.InflateState.abind (ubsan_halts.ZlibSpec.zmodel.InflateState.amodify (fun w =>
    ubsan_halts.ZlibSpec.zmodel.InflateState.LOAD (InflateFastU.inflate_fast
    (ubsan_halts.ZlibSpec.zmodel.InflateState.RESTORE w)))) (fun _ =>
  ubsan_halts.ZlibSpec.zmodel.InflateState.abind (ubsan_halts.ZlibSpec.zmodel.InflateState.gs (fun s => s)) (fun s =>
  if ubsan_halts.ZlibSpec.zmodel.InflateState.is_mode s =? ubsan_halts.ZlibSpec.zmodel.InflateState.TYPE then
    InflateArmsU.set_back ubsan_halts.ZlibSpec.zmodel.InflateState.ivar_ref (-1) else
    ubsan_halts.ZlibSpec.zmodel.InflateState.aret tt)).

Lemma arm_LEN_eq : forall w, InflateArmsU.arm_LEN ubsan_halts.ZlibSpec.zmodel.InflateState.ivar_ref w =
  ubsan_halts.ZlibSpec.zmodel.InflateState.abind (ubsan_halts.ZlibSpec.zmodel.InflateState.gr (fun r => r)) (fun r =>
    if ubsan_halts.ZlibSpec.zmodel.InflateState.iv_fast ubsan_halts.ZlibSpec.zmodel.InflateState.ivar_ref && (6 <=?
      ubsan_halts.ZlibSpec.zmodel.InflateState.ir_have r) && (258 <=? ubsan_halts.ZlibSpec.zmodel.InflateState.ir_left
      r) && (ubsan_halts.ZlibSpec.zmodel.InflateState.ir_bits r <? 8)
    then len_fast
    else ubsan_halts.ZlibSpec.zmodel.InflateState.abind (InflateArmsU.set_back
      ubsan_halts.ZlibSpec.zmodel.InflateState.ivar_ref 0) (fun _ =>
         ubsan_halts.ZlibSpec.zmodel.InflateState.abind (ubsan_halts.ZlibSpec.zmodel.InflateState.gs (fun s => s)) (fun
           s => dseq (ubsan_halts.ZlibSpec.zmodel.InflateState.is_lencode s)
           (ubsan_halts.ZlibSpec.zmodel.InflateState.is_lenbits s) KLens len_tail))) w.
Proof. reflexivity. Qed.

Lemma abind_setback : forall {B} v (g : unit -> ubsan_halts.ZlibSpec.zmodel.InflateState.AM B) w,
  ubsan_halts.ZlibSpec.zmodel.InflateState.abind (InflateArmsU.set_back
    ubsan_halts.ZlibSpec.zmodel.InflateState.ivar_ref v) g w = g tt (ubsan_halts.ZlibSpec.zmodel.InflateState.wset_s w
    (ubsan_halts.ZlibSpec.zmodel.InflateState.iset_back (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w) v)).
Proof. reflexivity. Qed.

Lemma set_back_eq : forall v w,
  InflateArmsU.set_back ubsan_halts.ZlibSpec.zmodel.InflateState.ivar_ref v w =
    ubsan_halts.ZlibSpec.zmodel.InflateState.ARun tt (ubsan_halts.ZlibSpec.zmodel.InflateState.wset_s w
    (ubsan_halts.ZlibSpec.zmodel.InflateState.iset_back (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w) v)).
Proof. reflexivity. Qed.

(** RT's LEN with the fast-path guard false: the slow branch, verbatim. *)
Lemma inf_LEN_slow : forall q,
  (6 <=? ZBitsIn.br_have (UB.Spec.PngModel.Inflate.q_br q)) && (258 <=? UB.Spec.PngModel.Inflate.o_left
    (UB.Spec.PngModel.Inflate.q_ob q)) = false ->
  UB.Spec.PngModel.Inflate.inf_LEN q =
  match UB.Spec.PngModel.Inflate.inf_decode UB.Spec.PngModel.Inflate.sub_len (UB.Spec.PngModel.Inflate.tbl_of
    (UB.Spec.PngModel.Inflate.q_st q) (UB.Spec.PngModel.Inflate.t_lencode (UB.Spec.PngModel.Inflate.s_tab
    (UB.Spec.PngModel.Inflate.q_st q))))
          (UB.Spec.PngModel.Inflate.t_lenbits (UB.Spec.PngModel.Inflate.s_tab (UB.Spec.PngModel.Inflate.q_st q)))
            (UB.Spec.PngModel.Inflate.q_br q) with
  | UB.Spec.PngModel.Inflate.DecFuel => UB.Spec.PngModel.Inflate.InfFuel
  | UB.Spec.PngModel.Inflate.DecLeave b' => UB.Spec.PngModel.Inflate.InfLeave (UB.Spec.PngModel.Inflate.qset_br
    (UB.Spec.PngModel.Inflate.qset_st q (UB.Spec.PngModel.Inflate.set_back (UB.Spec.PngModel.Inflate.q_st q) 0)) b')
  | UB.Spec.PngModel.Inflate.DecOk h b' nb =>
      let q0 := UB.Spec.PngModel.Inflate.qset_st q (UB.Spec.PngModel.Inflate.set_back (UB.Spec.PngModel.Inflate.q_st q)
        0) in
      let q1 := UB.Spec.PngModel.Inflate.qset_br (UB.Spec.PngModel.Inflate.qset_st q0
        (UB.Spec.PngModel.Inflate.set_length (UB.Spec.PngModel.Inflate.set_back (UB.Spec.PngModel.Inflate.q_st q0) (0 +
        nb)) (Base.c_val h))) b' in
      if Base.c_op h =? 0 then UB.Spec.PngModel.Inflate.InfCont (UB.Spec.PngModel.Inflate.qmode q1
        UB.Spec.PngModel.Inflate.M_LIT)
      else if negb (Z.land (Base.c_op h) 32 =? 0) then
        UB.Spec.PngModel.Inflate.InfCont (UB.Spec.PngModel.Inflate.qmode (UB.Spec.PngModel.Inflate.qset_st q1
          (UB.Spec.PngModel.Inflate.set_back (UB.Spec.PngModel.Inflate.q_st q1) (-1))) UB.Spec.PngModel.Inflate.M_TYPE)
      else if negb (Z.land (Base.c_op h) 64 =? 0) then UB.Spec.PngModel.Inflate.InfCont (UB.Spec.PngModel.Inflate.qbad
        q1 UB.Spec.PngModel.InflateFast.MSG_LIT_LEN_CODE)
      else UB.Spec.PngModel.Inflate.inf_LENEXT (UB.Spec.PngModel.Inflate.qmode (UB.Spec.PngModel.Inflate.qset_st q1
        (UB.Spec.PngModel.Inflate.set_extra (UB.Spec.PngModel.Inflate.q_st q1) (Z.land (Base.c_op h) 15)))
        UB.Spec.PngModel.Inflate.M_LENEXT)
  end.
Proof. intros q G. unfold UB.Spec.PngModel.Inflate.inf_LEN. cbv zeta. rewrite G. reflexivity. Qed.

(** zlib 1.4: RT14's LEN with 1.4's gate false: the same slow branch. *)
Lemma inf_LEN14_slow : forall q,
  (6 <=? ZBitsIn.br_have (UB.Spec.PngModel.Inflate.q_br q)) && (258 <=? UB.Spec.PngModel.Inflate.o_left
    (UB.Spec.PngModel.Inflate.q_ob q)) && (ZBitsIn.br_bits (UB.Spec.PngModel.Inflate.q_br q) <? 8) = false ->
  UB.Spec.PngModel.Inflate14.inf_LEN14 q =
  match UB.Spec.PngModel.Inflate.inf_decode UB.Spec.PngModel.Inflate.sub_len (UB.Spec.PngModel.Inflate.tbl_of
    (UB.Spec.PngModel.Inflate.q_st q) (UB.Spec.PngModel.Inflate.t_lencode (UB.Spec.PngModel.Inflate.s_tab
    (UB.Spec.PngModel.Inflate.q_st q))))
          (UB.Spec.PngModel.Inflate.t_lenbits (UB.Spec.PngModel.Inflate.s_tab (UB.Spec.PngModel.Inflate.q_st q)))
            (UB.Spec.PngModel.Inflate.q_br q) with
  | UB.Spec.PngModel.Inflate.DecFuel => UB.Spec.PngModel.Inflate.InfFuel
  | UB.Spec.PngModel.Inflate.DecLeave b' => UB.Spec.PngModel.Inflate.InfLeave (UB.Spec.PngModel.Inflate.qset_br
    (UB.Spec.PngModel.Inflate.qset_st q (UB.Spec.PngModel.Inflate.set_back (UB.Spec.PngModel.Inflate.q_st q) 0)) b')
  | UB.Spec.PngModel.Inflate.DecOk h b' nb =>
      let q0 := UB.Spec.PngModel.Inflate.qset_st q (UB.Spec.PngModel.Inflate.set_back (UB.Spec.PngModel.Inflate.q_st q)
        0) in
      let q1 := UB.Spec.PngModel.Inflate.qset_br (UB.Spec.PngModel.Inflate.qset_st q0
        (UB.Spec.PngModel.Inflate.set_length (UB.Spec.PngModel.Inflate.set_back (UB.Spec.PngModel.Inflate.q_st q0) (0 +
        nb)) (Base.c_val h))) b' in
      if Base.c_op h =? 0 then UB.Spec.PngModel.Inflate.InfCont (UB.Spec.PngModel.Inflate.qmode q1
        UB.Spec.PngModel.Inflate.M_LIT)
      else if negb (Z.land (Base.c_op h) 32 =? 0) then
        UB.Spec.PngModel.Inflate.InfCont (UB.Spec.PngModel.Inflate.qmode (UB.Spec.PngModel.Inflate.qset_st q1
          (UB.Spec.PngModel.Inflate.set_back (UB.Spec.PngModel.Inflate.q_st q1) (-1))) UB.Spec.PngModel.Inflate.M_TYPE)
      else if negb (Z.land (Base.c_op h) 64 =? 0) then UB.Spec.PngModel.Inflate.InfCont (UB.Spec.PngModel.Inflate.qbad
        q1 UB.Spec.PngModel.InflateFast.MSG_LIT_LEN_CODE)
      else UB.Spec.PngModel.Inflate.inf_LENEXT (UB.Spec.PngModel.Inflate.qmode (UB.Spec.PngModel.Inflate.qset_st q1
        (UB.Spec.PngModel.Inflate.set_extra (UB.Spec.PngModel.Inflate.q_st q1) (Z.land (Base.c_op h) 15)))
        UB.Spec.PngModel.Inflate.M_LENEXT)
  end.
Proof. intros q G. unfold UB.Spec.PngModel.Inflate14.inf_LEN14. cbv zeta. rewrite G. reflexivity. Qed.

(** zlib 1.4: RT14's LEN on 1.4's fast path is RT's ([Inflate14.inf_LEN14_low]). *)
Lemma inf_LEN14_fast : forall q,
  6 <= ZBitsIn.br_have (UB.Spec.PngModel.Inflate.q_br q) -> 258 <= UB.Spec.PngModel.Inflate.o_left
    (UB.Spec.PngModel.Inflate.q_ob q) -> ZBitsIn.br_bits (UB.Spec.PngModel.Inflate.q_br q) < 8 ->
  UB.Spec.PngModel.Inflate14.inf_LEN14 q = match UB.Spec.PngModel.InflateFast.if_model (fast_args q) with
                     | None => UB.Spec.PngModel.Inflate.InfFuel
                     | Some y => UB.Spec.PngModel.Inflate.InfCont (fast_res (fast_q5 q y))
                     end.
Proof. intros q H6 H258 Hb. rewrite (UB.Spec.PngModel.Inflate14.inf_LEN14_low q Hb). exact (inf_LEN_fast q H6 H258).
  Qed.

Lemma q5_mode : forall q y, UB.Spec.PngModel.Inflate.q_mode (fast_q5 q y) =
  match UB.Spec.PngModel.InflateFast.y_exit y with UB.Spec.PngModel.InflateFast.ExLen => UB.Spec.PngModel.Inflate.q_mode
    q | UB.Spec.PngModel.InflateFast.ExType => UB.Spec.PngModel.Inflate.M_TYPE | UB.Spec.PngModel.InflateFast.ExBad _ =>
    UB.Spec.PngModel.Inflate.M_BAD end.
Proof. intros q y. unfold fast_q5. destruct (UB.Spec.PngModel.InflateFast.y_exit y); reflexivity. Qed.

Lemma fast_res_notype : forall q5, UB.Spec.PngModel.Inflate.q_mode q5 <> UB.Spec.PngModel.Inflate.M_TYPE -> fast_res q5
  = q5.
Proof. intros q5 H. unfold fast_res. destruct (UB.Spec.PngModel.Inflate.q_mode q5); try reflexivity. contradiction. Qed.

Lemma fast_res_type : forall q5, UB.Spec.PngModel.Inflate.q_mode q5 = UB.Spec.PngModel.Inflate.M_TYPE ->
  fast_res q5 = UB.Spec.PngModel.Inflate.qset_st q5 (UB.Spec.PngModel.Inflate.set_back (UB.Spec.PngModel.Inflate.q_st
    q5) (-1)).
Proof. intros q5 H. unfold fast_res. rewrite H. reflexivity. Qed.

Lemma tent_len : forall h, code_rng h -> tent KLens (Base.code_enc h) -> tsub KLens (Base.c_op h) = false ->
  Base.c_op h <> 0 -> Z.land (Base.c_op h) 64 = 0 ->
  0 <= Z.land (Base.c_op h) 15 <= 5 /\ Base.c_val h + 2 ^ Z.land (Base.c_op h) 15 <= 259.
Proof.
  intros h Hr Ht Hs H0 H64. unfold tent in Ht. cbv zeta iota beta in Ht.
  rewrite (enc_op _ Hr), (enc_val _ Hr) in Ht.
  destruct Ht as (H16 & Hl).
  unfold tsub in Hs. apply andb_false_iff in Hs.
  assert (H240 : Z.land (Base.c_op h) 240 <> 0).
  { destruct Hs as [Hs|Hs].
    - apply negb_false_iff, Z.eqb_eq in Hs. contradiction.
    - apply Z.eqb_neq in Hs. exact Hs. }
  destruct (Z.eq_dec (Z.land (Base.c_op h) 16) 0) as [E|E].
  - exfalso. apply H240. apply Hl; assumption.
  - destruct (H16 E) as (A & B). split; [|exact B]. split; [apply Z.land_nonneg; lia | exact A].
Qed.

Lemma arm_LEN_ok : forall w q,
  inv w q -> UB.Spec.PngModel.Inflate.q_mode q = UB.Spec.PngModel.Inflate.M_LEN ->
  step_ok (InflateArmsU.arm_LEN ubsan_halts.ZlibSpec.zmodel.InflateState.ivar_ref w)
    (UB.Spec.PngModel.Inflate14.inf_LEN14 q).
Proof.
  intros w q [H Ht] Hmode. unfold imode in Ht. rewrite Hmode in Ht.
  assert (Hb : icb w q) by (split; assumption).
  assert (Hnh : UB.Spec.PngModel.Inflate.q_mode q <> UB.Spec.PngModel.Inflate.M_HEAD) by (rewrite Hmode; discriminate).
  pose proof (icore_regs w q H) as (Hput & Hleft & Hhave & _ & Hp0 & Hl0 & H31 & _).
  rewrite arm_LEN_eq. cbn [ubsan_halts.ZlibSpec.zmodel.InflateState.abind ubsan_halts.ZlibSpec.zmodel.InflateState.gr].
  pose proof (icore_brel _ _ H) as (_ & Hbits & _).
  rewrite Hhave, Hleft, Hbits. cbn [ubsan_halts.ZlibSpec.zmodel.InflateState.iv_fast
    ubsan_halts.ZlibSpec.zmodel.InflateState.ivar_ref andb].
  destruct ((6 <=? ZBitsIn.br_have (UB.Spec.PngModel.Inflate.q_br q)) && (258 <=? UB.Spec.PngModel.Inflate.o_left
    (UB.Spec.PngModel.Inflate.q_ob q)) && (ZBitsIn.br_bits (UB.Spec.PngModel.Inflate.q_br q) <? 8)) eqn:G.
  - (* the fast path (zlib 1.4: bits < 8 too) *)
    apply andb_true_iff in G. destruct G as [G Gb8]. apply Z.ltb_lt in Gb8.
    apply andb_true_iff in G. destruct G as [G6 G258]. apply Z.leb_le in G6, G258.
    rewrite (inf_LEN14_fast q G6 G258 Gb8).
    destruct (UB.Spec.PngModel.InflateFast.if_model (fast_args q)) as [y|] eqn:Ey; [|exact I].
    destruct (UB.Spec.PngModel.InflateFast.y_exit y) as [| |m] eqn:Ex.
    3: { apply step_ok_bad. rewrite fast_res_notype by (rewrite q5_mode, Ex; discriminate).
         rewrite q5_mode, Ex. reflexivity. }
    all: assert (Hnb : forall m, UB.Spec.PngModel.InflateFast.y_exit y <> UB.Spec.PngModel.InflateFast.ExBad m) by
      (intros m; rewrite Ex; discriminate).
    all: destruct (inflate_fast_sim w q y H Ht Hmode G6 G258 Ey Hnb) as [Hc5 Ht5].
    all: unfold len_fast; cbn [ubsan_halts.ZlibSpec.zmodel.InflateState.abind
      ubsan_halts.ZlibSpec.zmodel.InflateState.amodify ubsan_halts.ZlibSpec.zmodel.InflateState.gs].
    all: revert Hc5 Ht5; generalize (ubsan_halts.ZlibSpec.zmodel.InflateState.LOAD (InflateFastU.inflate_fast
      (ubsan_halts.ZlibSpec.zmodel.InflateState.RESTORE w))) as W5; intros W5 Hc5 Ht5.
    all: pose proof (q5_mode q y) as Hm5; rewrite Ex in Hm5.
    all: rewrite (icore_mode _ _ Hc5), Hm5.
    + (* back in LEN *)
      rewrite Hmode. replace (UB.Spec.PngModel.Inflate.m_val UB.Spec.PngModel.Inflate.M_LEN =?
        ubsan_halts.ZlibSpec.zmodel.InflateState.TYPE) with false by reflexivity.
      cbn [ubsan_halts.ZlibSpec.zmodel.InflateState.aret]. rewrite fast_res_notype by (rewrite Hm5, Hmode;
        discriminate).
      apply step_ok_cont. apply inv_blk; [split; assumption | left; rewrite Hm5; exact Hmode].
    + (* end of block: TYPE *)
      replace (UB.Spec.PngModel.Inflate.m_val UB.Spec.PngModel.Inflate.M_TYPE =?
        ubsan_halts.ZlibSpec.zmodel.InflateState.TYPE) with true by reflexivity.
      rewrite set_back_eq, (fast_res_type _ Hm5).
      apply step_ok_cont. apply inv_type; [|exact Hm5].
      apply T_back; [exact Hc5 | reflexivity].
  - (* the slow path *)
    rewrite (inf_LEN14_slow q G). cbv zeta.
    pose proof (icore_tab w q H) as (Hlb & _).
    rewrite abind_setback. cbv beta. cbn [ubsan_halts.ZlibSpec.zmodel.InflateState.abind
      ubsan_halts.ZlibSpec.zmodel.InflateState.gs].
    autorewrite with s5w s5i_back.
    destruct (UB.Spec.PngModel.Inflate.inf_decode UB.Spec.PngModel.Inflate.sub_len (UB.Spec.PngModel.Inflate.tbl_of
      (UB.Spec.PngModel.Inflate.q_st q) (UB.Spec.PngModel.Inflate.t_lencode (UB.Spec.PngModel.Inflate.s_tab
      (UB.Spec.PngModel.Inflate.q_st q))))
                (UB.Spec.PngModel.Inflate.t_lenbits (UB.Spec.PngModel.Inflate.s_tab (UB.Spec.PngModel.Inflate.q_st q)))
                  (UB.Spec.PngModel.Inflate.q_br q)) as [h b' nb|b'|] eqn:Ed.
    3: { exact I. }
    2: { apply step_ok_leave_ok. exact (icore_ret w q H). }
    rewrite <- Hlb in Ed.
    assert (Hcb0 : icb (ubsan_halts.ZlibSpec.zmodel.InflateState.wset_s w
      (ubsan_halts.ZlibSpec.zmodel.InflateState.iset_back (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w) 0))
      (UB.Spec.PngModel.Inflate.qset_st q (UB.Spec.PngModel.Inflate.set_back (UB.Spec.PngModel.Inflate.q_st q) 0)))
      by (apply B_back; [exact Hb | reflexivity]).
    assert (Htv : tview (ubsan_halts.ZlibSpec.zmodel.InflateState.code_at (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s
      (ubsan_halts.ZlibSpec.zmodel.InflateState.wset_s w (ubsan_halts.ZlibSpec.zmodel.InflateState.iset_back
      (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w) 0))) (ubsan_halts.ZlibSpec.zmodel.InflateState.is_lencode
      (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w)))
                        (UB.Spec.PngModel.Inflate.tbl_of (UB.Spec.PngModel.Inflate.q_st q)
                          (UB.Spec.PngModel.Inflate.t_lencode (UB.Spec.PngModel.Inflate.s_tab
                          (UB.Spec.PngModel.Inflate.q_st q))))
                        (ubsan_halts.ZlibSpec.zmodel.InflateState.is_lenbits
                          (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w)) KLens).
    { rewrite (code_at_codes (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w)) by (autorewrite with s5w s5i_back;
      reflexivity).
      exact (proj1 Ht). }
    destruct (dseq_sim KLens (ubsan_halts.ZlibSpec.zmodel.InflateState.is_lencode
      (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w)) (ubsan_halts.ZlibSpec.zmodel.InflateState.is_lenbits
      (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w))
                (UB.Spec.PngModel.Inflate.tbl_of (UB.Spec.PngModel.Inflate.q_st q) (UB.Spec.PngModel.Inflate.t_lencode
                  (UB.Spec.PngModel.Inflate.s_tab (UB.Spec.PngModel.Inflate.q_st q)))) len_tail
                (ubsan_halts.ZlibSpec.zmodel.InflateState.wset_s w (ubsan_halts.ZlibSpec.zmodel.InflateState.iset_back
                  (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w) 0)) (UB.Spec.PngModel.Inflate.qset_st q
                  (UB.Spec.PngModel.Inflate.set_back (UB.Spec.PngModel.Inflate.q_st q) 0))
                h b' nb Hcb0 Htv Ed)
      as (W1 & E1 & Hc1 & Hr & Hte & Hts).
    rewrite E1. unfold len_tail.
    rewrite abind_us. cbv beta.
    rewrite (enc_op _ Hr), (enc_val _ Hr).
    pose proof (B_length _ _ (Base.c_val h) (Base.c_val h) Hc1 eq_refl) as Hc2.
    match type of Hc2 with icb ?W ?Q => set (W2 := W) in *; set (Q2 := Q) in * end.
    assert (Hnh2 : ubsan_halts.ZlibSpec.zmodel.InflateState.is_mode (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s W2) <>
      ubsan_halts.ZlibSpec.zmodel.InflateState.HEAD) by (apply (icore_not_head _ _ (proj1 Hc2)); exact Hnh).
    destruct (Z.eqb_spec (Base.c_op h) 0) as [Eop|Eop].
    { (* a literal *)
      cbn [ubsan_halts.ZlibSpec.zmodel.InflateArms.set_mode ubsan_halts.ZlibSpec.zmodel.InflateState.us]. apply
        step_ok_cont.
      apply inv_blk; [|right; left; reflexivity].
      apply B_mode; [exact Hc2 | exact Hnh2 | reflexivity]. }
    destruct (Z.eqb_spec (Z.land (Base.c_op h) 32) 0) as [E32|E32].
    2: { (* end of block *)
      cbn [negb]. rewrite abind_setback. cbv beta. cbn [ubsan_halts.ZlibSpec.zmodel.InflateArms.set_mode
        ubsan_halts.ZlibSpec.zmodel.InflateState.us].
      apply step_ok_cont. apply inv_type; [|reflexivity].
      apply T_mode; [| | reflexivity].
      - apply T_back; [exact (proj1 Hc2) | reflexivity].
      - autorewrite with s5w s5i_back. exact Hnh2. }
    destruct (Z.eqb_spec (Z.land (Base.c_op h) 64) 0) as [E64|E64].
    2: { cbn [negb]. apply step_ok_bad. reflexivity. }
    (* a length: LENEXT *)
    cbn [negb]. rewrite abind_us. cbv beta. cbn [ubsan_halts.ZlibSpec.zmodel.InflateState.abind
      ubsan_halts.ZlibSpec.zmodel.InflateArms.set_mode ubsan_halts.ZlibSpec.zmodel.InflateState.us].
    pose proof (B_extra _ _ (Z.land (Base.c_op h) 15) (Z.land (Base.c_op h) 15) Hc2 eq_refl) as Hc3.
    destruct (tent_len h Hr Hte Hts Eop E64) as (HE & HL).
    pose proof Hr as (_ & _ & Hval).
    apply arm_LENEXT_ok'; [| reflexivity | | |].
    + apply B_mode; [exact Hc3 | | reflexivity].
      autorewrite with s5w s5i_extra. exact Hnh2.
    + rt_cbn. exact HE.
    + rt_cbn. lia.
    + rt_cbn. exact HL.
Qed.

Lemma arm_LEN__ok : forall w q,
  inv w q -> UB.Spec.PngModel.Inflate.q_mode q = UB.Spec.PngModel.Inflate.M_LEN_ ->
  step_ok (InflateArmsU.arm_LEN_ ubsan_halts.ZlibSpec.zmodel.InflateState.ivar_ref w)
    (UB.Spec.PngModel.Inflate14.inf_LEN_14 q).
Proof.
  intros w q [H Ht] Hmode. unfold imode in Ht. rewrite Hmode in Ht.
  unfold InflateArmsU.arm_LEN_, UB.Spec.PngModel.Inflate14.inf_LEN_14. cbn
    [ubsan_halts.ZlibSpec.zmodel.InflateState.abind ubsan_halts.ZlibSpec.zmodel.InflateArms.set_mode
    ubsan_halts.ZlibSpec.zmodel.InflateState.us].
  apply arm_LEN_ok; [|reflexivity].
  apply inv_blk; [|left; reflexivity].
  apply B_mode; [split; assumption | | reflexivity].
  apply (icore_not_head _ _ H). rewrite Hmode. discriminate.
Qed.

End RtBudS.
