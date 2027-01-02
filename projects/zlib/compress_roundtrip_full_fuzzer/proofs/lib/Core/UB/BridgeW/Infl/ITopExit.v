(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* U twin of                         (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(* P4 merged UB world (pc-inflate           ,                     ): live references to the other side's twins re-pointed. *)
(* BridgeW twin of                         (md5                                 ), pc-inflate           , I3a; module paths only *)
(** * Bridge.Infl.ITopExit — the end of the harness's inflate call ([inf_leave]), both models.

    Part of ITop (group I's top; owner: the part C lead,               ).  When the loop has
    left in a state related by [IInv.ifin] with [Z_STREAM_END], each model's [inf_leave]
    ([inflate.c:1243-1273]) returns [Z_STREAM_END] and the bytes [[0, put)] of its output
    buffer: [ifin] has [out = left] (CHECK restarted the         ) and an unallocated window
    ([wsize = 0]), so [updatewindow] is not called, nothing is added to the totals or the check
    value, and [ret] is not rewritten to [Z_BUF_ERROR]. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.Prog
  ubsan_halts.ZlibSpec.zmodel.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZlibSpec.zmodel.InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZlibSpec.zmodel.Inflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.ZlibSpec.zmodel.InflateU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Spec.PngModel.Base.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Spec.PngModel.ZBitsIn.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.Spec.PngModel.Inflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.BridgeM.IRelArr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeM.IRelInfl.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.BridgeM.S5IFields.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeW.Infl.IInv.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.


From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Lemma wrap64_small : forall x, 0 <= x < 2 ^ 64 -> wrap64 x = x.
Proof.
  intros x Hx. unfold wrap64. change 18446744073709551615 with (Z.ones 64).
  rewrite Z.land_ones by lia. apply Z.mod_small. exact Hx.
Qed.

(* ------------------------------------------------------------------------- *)
(* S5                                                                        *)
(* ------------------------------------------------------------------------- *)

(* I3a stage 2 (pc-inflate           ): [ifin] now admits the raw end ([out] not restarted); the two leaves below
   keep their zlib / gzip reading by asking [out = left] beside it. *)
Theorem s5_leave : forall (St : Type) (hooks : zhooks St) w q (chs : St),
  ifin w q -> ubsan_halts.ZlibSpec.zmodel.InflateState.ir_out (ubsan_halts.ZlibSpec.zmodel.InflateState.w_r w) =
    ubsan_halts.ZlibSpec.zmodel.InflateState.ir_left (ubsan_halts.ZlibSpec.zmodel.InflateState.w_r w) ->
    UB.Spec.PngModel.Inflate.q_ret q = Base.Z_STREAM_END ->
  exists s' zr, InflateU.inf_leave hooks Z_NO_FLUSH w chs = MRet ((s', zr), chs)
    /\ zr_output zr = arr_slice (ubsan_halts.ZlibSpec.zmodel.InflateState.ic_outbuf
      (ubsan_halts.ZlibSpec.zmodel.InflateState.w_c w)) 0 (ubsan_halts.ZlibSpec.zmodel.InflateState.ir_put
      (ubsan_halts.ZlibSpec.zmodel.InflateState.w_r w))
    /\ zr_rc zr = Z_STREAM_END
    /\ zs_total_out (zr_strm zr) = ubsan_halts.ZlibSpec.zmodel.InflateState.ir_put
      (ubsan_halts.ZlibSpec.zmodel.InflateState.w_r w).
Proof.
  intros St hooks w q chs [Hrel [Hfo [Hws Hpl]]] Hout Hret.
  assert (Htot : ubsan_halts.ZlibSpec.zmodel.InflateState.ic_total_out (ubsan_halts.ZlibSpec.zmodel.InflateState.w_c w)
    = ubsan_halts.ZlibSpec.zmodel.InflateState.ir_put (ubsan_halts.ZlibSpec.zmodel.InflateState.w_r w)).
  { unfold ifin_out in Hfo. cbv zeta in Hfo. destruct Hfo as [[_ T] | [O T]]; [exact T | lia]. }
  destruct Hrel as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hp0 & Hl0 & _ & _ & _ & _ & _ & Hr).
  assert (Hr' : ubsan_halts.ZlibSpec.zmodel.InflateState.ir_ret (ubsan_halts.ZlibSpec.zmodel.InflateState.w_r w) =
    Z_STREAM_END) by (rewrite Hr, Hret; reflexivity).
  destruct w as [s c r]. cbn [ubsan_halts.ZlibSpec.zmodel.InflateState.w_s ubsan_halts.ZlibSpec.zmodel.InflateState.w_c
    ubsan_halts.ZlibSpec.zmodel.InflateState.w_r] in *.
  unfold InflateU.inf_leave, ubsan_halts.ZlibSpec.zmodel.InflateState.RESTORE. cbv beta zeta. cbn
    [ubsan_halts.ZlibSpec.zmodel.InflateState.w_s ubsan_halts.ZlibSpec.zmodel.InflateState.w_c
    ubsan_halts.ZlibSpec.zmodel.InflateState.w_r].
  autorewrite with s5ic_avail_in s5ic_next_in s5ic_avail_out s5ic_next_out s5i_bits s5i_hold.
  (*         (zmodel port): zmodel's [inf_leave] asks for [updatewindow] first, on [out != avail_out] itself, as
     inflate.c does; [ifin]'s [out = left] and unallocated window skip it at every flush, Z_NO_FLUSH included *)
  rewrite Hws, Hout. change (negb (0 =? 0)) with false. cbn [negb andb orb].
  match goal with |- context [negb (?a =? ?b) && _] =>
    replace (a =? b) with true by (symmetry; apply Z.eqb_eq; reflexivity) end.
  cbn [negb andb orb sbind sret mbind fst snd].
  rewrite Z.sub_diag. change (wrap32 0) with 0.
  change (negb (0 =? 0)) with false. rewrite andb_false_r. cbv beta iota zeta.
  autorewrite with s5ic_data_type s5ic_total_out s5ic_total_in s5i_total s5i_bits s5i_hold.
  rewrite Hr'. change (Z_STREAM_END =? Z_OK) with false. rewrite andb_false_r.
  eexists _, _. split; [reflexivity|].
  unfold ubsan_halts.ZlibSpec.zmodel.InflateState.zret_of_icall,
    ubsan_halts.ZlibSpec.zmodel.InflateState.zstrm_of_icall. cbn [zr_output zr_rc zr_strm zs_total_out].
  autorewrite with s5ic_data_type s5ic_total_out s5ic_total_in s5ic_avail_in s5ic_next_in
    s5ic_avail_out s5ic_next_out.
  split; [reflexivity|]. split; [reflexivity|].
  rewrite Htot, Z.add_0_r. apply wrap64_small. lia.
Qed.

(* ------------------------------------------------------------------------- *)
(* RT                                                                        *)
(* ------------------------------------------------------------------------- *)

Theorem rt_leave : forall c w q,
  ifin w q -> ubsan_halts.ZlibSpec.zmodel.InflateState.ir_out (ubsan_halts.ZlibSpec.zmodel.InflateState.w_r w) =
    ubsan_halts.ZlibSpec.zmodel.InflateState.ir_left (ubsan_halts.ZlibSpec.zmodel.InflateState.w_r w) ->
    UB.Spec.PngModel.Inflate.q_ret q = Base.Z_STREAM_END ->
  UB.Spec.PngModel.Inflate.q_ob (fst (UB.Spec.PngModel.Inflate.inf_leave c q)) = UB.Spec.PngModel.Inflate.q_ob q /\ snd
    (UB.Spec.PngModel.Inflate.inf_leave c q) = Base.Z_STREAM_END.
Proof.
  intros c w q [Hrel [_ [Hws _]]] Hout Hret.
  destruct Hrel as ((_ & Hw & _) & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hlo & _ & _ & _ & _ & _ & _ & Ho & _).
  destruct Hw as (_ & Hwsz & _).
  assert (Hq : UB.Spec.PngModel.Inflate.q_out q = UB.Spec.PngModel.Inflate.o_left (UB.Spec.PngModel.Inflate.q_ob q)) by
    congruence.
  assert (Hw0 : UB.Spec.PngModel.Inflate.w_wsize (UB.Spec.PngModel.Inflate.s_win (UB.Spec.PngModel.Inflate.q_st q)) = 0)
    by congruence.
  unfold UB.Spec.PngModel.Inflate.inf_leave, UB.Spec.PngModel.Inflate.q_restore. cbv beta zeta.
  cbn [UB.Spec.PngModel.Inflate.qset_st UB.Spec.PngModel.Inflate.q_st UB.Spec.PngModel.Inflate.q_ob
    UB.Spec.PngModel.Inflate.q_out UB.Spec.PngModel.Inflate.q_ret UB.Spec.PngModel.Inflate.set_bits
    UB.Spec.PngModel.Inflate.set_hold UB.Spec.PngModel.Inflate.s_win].
  rewrite Hw0, Hq, !Z.eqb_refl. cbn [negb andb orb].
  unfold UB.Spec.PngModel.Inflate.inf_leave_tail. cbv beta zeta.
  destruct (negb _ && negb _);
    cbn [UB.Spec.PngModel.Inflate.q_ob UB.Spec.PngModel.Inflate.q_ret UB.Spec.PngModel.Inflate.q_st
      UB.Spec.PngModel.Inflate.q_z UB.Spec.PngModel.Inflate.qset_ret UB.Spec.PngModel.Inflate.qset_z
      UB.Spec.PngModel.Inflate.qset_out UB.Spec.PngModel.Inflate.qset_in UB.Spec.PngModel.Inflate.qset_st
         UB.Spec.PngModel.Inflate.qcheck fst snd];
    rewrite Hret; change (Base.Z_STREAM_END =? Base.Z_OK) with false; rewrite andb_false_r;
    (split; reflexivity).
Qed.

(** The tail of [inf_leave] keeps [ret] unless it is [Z_OK]. *)
Lemma rt_tail_ret : forall c q1 wrote,
  snd (UB.Spec.PngModel.Inflate.inf_leave_tail c q1 wrote) = Base.Z_STREAM_END -> UB.Spec.PngModel.Inflate.q_ret q1 =
    Base.Z_STREAM_END.
Proof.
  intros c q1 wrote H. unfold UB.Spec.PngModel.Inflate.inf_leave_tail in H. cbv beta zeta in H.
  destruct (negb _ && negb _);
    cbn [UB.Spec.PngModel.Inflate.q_ob UB.Spec.PngModel.Inflate.q_ret UB.Spec.PngModel.Inflate.q_st
      UB.Spec.PngModel.Inflate.q_z UB.Spec.PngModel.Inflate.qset_ret UB.Spec.PngModel.Inflate.qset_z
      UB.Spec.PngModel.Inflate.qset_out UB.Spec.PngModel.Inflate.qset_in UB.Spec.PngModel.Inflate.qset_st
         UB.Spec.PngModel.Inflate.qcheck fst snd] in H;
    (destruct (_ && (UB.Spec.PngModel.Inflate.q_ret q1 =? Base.Z_OK)); [vm_compute in H; discriminate H | exact H]).
Qed.

(** The converse the top needs: RT's call returns [Z_STREAM_END] only from a loop exit that
    carried it ([inf_leave] rewrites only [Z_OK], and its allocation failure is [Z_MEM_ERROR]). *)
Theorem rt_leave_ret : forall c q,
  snd (UB.Spec.PngModel.Inflate.inf_leave c q) = Base.Z_STREAM_END -> UB.Spec.PngModel.Inflate.q_ret q =
    Base.Z_STREAM_END.
Proof.
  intros c q H. unfold UB.Spec.PngModel.Inflate.inf_leave in H. cbv beta zeta in H.
  destruct (_ || _).
  - destruct (UB.Spec.PngModel.Inflate.uw _ _ _ _ _).
    + apply rt_tail_ret in H. unfold UB.Spec.PngModel.Inflate.q_restore in H. cbn [UB.Spec.PngModel.Inflate.qset_st
      UB.Spec.PngModel.Inflate.q_ret] in H. exact H.
    + vm_compute in H. discriminate H.
  - apply rt_tail_ret in H. unfold UB.Spec.PngModel.Inflate.q_restore in H. cbn [UB.Spec.PngModel.Inflate.qset_st
    UB.Spec.PngModel.Inflate.q_ret] in H. exact H.
Qed.

End RtBudS.
