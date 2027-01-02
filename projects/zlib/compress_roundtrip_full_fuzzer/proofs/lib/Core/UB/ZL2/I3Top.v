(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* U twin of             (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(* P4 merged UB world (pc-inflate           ,                     ): live references to the other side's twins re-pointed. *)
(** * ZL2.I3Top — I3a stage 1: RT's one inflate call is the zmodel's one call at the fresh handle, at every zlib and
      gzip windowBits of the harness (pc-inflate,           ;        I3a, R2/ZB3Top.b3_zero generalised)

    [i3_zg_zero]: at windowBits [iwb] with wrap 5 (zlib: 0, 8..15) or 6 (gzip: 16, 24..31), when RT's [zr_inf_call]
    from RT's inflateInit2(iwb) decodes all of F to x and returns Z_STREAM_END, the zmodel's one call at the fresh
    handle [iW [] p iwb] (inflateInit2(iwb) on all-zero junk, ZL2/I3Init) consumes all of F, writes x and returns
    Z_STREAM_END, at every window answer: [R2W.ZS2n.zdecH (iW [] p iwb) F x], I4a's premise.
    - premises beside the decode: F holds bytes, |F| + 4 < 2^32, |x| < 2^31, and at gzip F[2] = 8, F[3] = 0 (CM 8,
      FLG 0: the gzip header deflate writes with no gz_header set);
    - the lockstep is my BridgeW (BridgeM with icore's wrap / wbits conjuncts widened: wrap 5 or 6, wbits 0..15);
      the per-iwb start facts (RT's init, the relation of the two start states) are computed at each of the 18
      windowBits;
    - the rest is ZB3Top's text with rt_st31 / s0c replaced by rt_stW iwb / s0W iwb.
    Junk: the zero-junk handle only, as b3_zero;        's ZJunkW moves gz_look's handle to any junk, and the same
    SEQ argument at the fresh handle is I4c's (named there). *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.Inflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.ZlibSpec.zmodel.InflateU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.InflateArms.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.ZlibSpec.zmodel.InflateArmsU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.HarnessFacts.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.ZlibSpec.zmodel.HarnessFactsU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.ZlibSpec.zmodel.InflateInv.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.ZlibSpec.zmodel.InflateInvCall.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.ZlibSpec.zmodel.InflateInvApi.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.InflateInvW.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.ZlibSpec.zmodel.InflateInvC.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.ZlibSpec.zmodel.InflateInvLoop.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Spec.PngModel.Base.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Spec.PngModel.Chunk.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Spec.PngModel.ZBitsIn.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.Spec.PngModel.Inflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.Spec.PngModel.Codec.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.ZRepro.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.ZRepro14.   (* [14] *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.BridgeM.IRelArr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeM.IRelInfl.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeM.IFuelInfl.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.BridgeM.S5IFields.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeM.IRelInfl14.   (* [14] *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.BridgeM.IFuelInflT.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeW.Infl.IInv.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeW.Infl.ILoop.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeW.Infl.ITopExit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.GzI.IRealS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.GzI.IRealSU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.R2.ZRun.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.R2.ZS2Defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.R2.ZS2a.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.R2.ZS2f.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.R2.ZS2m.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.R2.ZTrack.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.R2W.ZS2n.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.ZL2.I3Init.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.


(* ------------------------------------------------------------------------- *)
(* RT at windowBits iwb                                                      *)
(* ------------------------------------------------------------------------- *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Definition rt_zW (iwb : Z) : UB.Spec.PngModel.Inflate.Strm :=
  match UB.Spec.PngModel.Inflate.inflateInit2
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.UB.Spec.PngModel.Codec.z_fresh
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.UB.Spec.PngModel.Codec.state_fresh iwb with Some (z,
    _) => z | None => OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.UB.Spec.PngModel.Codec.z_fresh end.
Definition rt_stW (iwb : Z) : UB.Spec.PngModel.Inflate.IState :=
  match UB.Spec.PngModel.Inflate.inflateInit2
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.UB.Spec.PngModel.Codec.z_fresh
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.UB.Spec.PngModel.Codec.state_fresh iwb with Some (_,
    s) => s | None => OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.UB.Spec.PngModel.Codec.state_fresh
    end.

End RtBudS.
Arguments rt_zW : simpl never.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.
End RtBudS.
Arguments rt_stW : simpl never.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Definition rt_argsW' (z : UB.Spec.PngModel.Inflate.Strm) (s : UB.Spec.PngModel.Inflate.IState) (enc : list Z) (n : Z) :
  UB.Spec.PngModel.Inflate.InfArgs :=
  {| UB.Spec.PngModel.Inflate.g_st := s; UB.Spec.PngModel.Inflate.g_state_null := false; UB.Spec.PngModel.Inflate.g_z :=
    z;
     UB.Spec.PngModel.Inflate.g_inbuf := Base.zlist enc; UB.Spec.PngModel.Inflate.g_next_in := 0;
     UB.Spec.PngModel.Inflate.g_avail_in :=
       OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.Spec.PngModel.Chunk.zlen enc;
       UB.Spec.PngModel.Inflate.g_in_null := false;
     UB.Spec.PngModel.Inflate.g_outbuf := Base.zzero; UB.Spec.PngModel.Inflate.g_next_out := 0;
     UB.Spec.PngModel.Inflate.g_avail_out := n; UB.Spec.PngModel.Inflate.g_out_null := false;
     UB.Spec.PngModel.Inflate.g_flush := 0; UB.Spec.PngModel.Inflate.g_walloc := true;
     UB.Spec.PngModel.Inflate.g_wfresh := Base.zzero |}.

Definition rt_argsW (iwb : Z) (enc : list Z) (n : Z) : UB.Spec.PngModel.Inflate.InfArgs := rt_argsW' (rt_zW iwb) (rt_stW
  iwb) enc n.

Lemma rt_callW_eq : forall z s enc n,
  ZRepro14.zr_inf_call14 0 s z enc n
  = match UB.Spec.PngModel.Inflate14.inf_loop14 (UB.Spec.PngModel.Inflate.inf_fuel (UB.Spec.PngModel.Inflate.inf_st0
    (rt_argsW' z s enc n))) (UB.Spec.PngModel.Inflate.inf_ctx (rt_argsW' z s enc n))
                      (UB.Spec.PngModel.Inflate.inf_st0 (rt_argsW' z s enc n)) with
    | Some (UB.Spec.PngModel.Inflate.InfRet q r) =>
        Some (r, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.Spec.PngModel.Chunk.zlen enc -
          ZBitsIn.br_have (UB.Spec.PngModel.Inflate.q_br q), UB.Spec.PngModel.Inflate.q_st q,
          UB.Spec.PngModel.Inflate.q_z q,
              UB.Spec.PngModel.Inflate.ob_slice (UB.Spec.PngModel.Inflate.q_ob q) 0 (UB.Spec.PngModel.Inflate.o_put
                (UB.Spec.PngModel.Inflate.q_ob q)))
    | Some (UB.Spec.PngModel.Inflate.InfLeave q) =>
        let '(q', r) := UB.Spec.PngModel.Inflate.inf_leave (UB.Spec.PngModel.Inflate.inf_ctx (rt_argsW' z s enc n)) q in
        Some (r, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.Spec.PngModel.Chunk.zlen enc -
          ZBitsIn.br_have (UB.Spec.PngModel.Inflate.q_br q'), UB.Spec.PngModel.Inflate.q_st q',
          UB.Spec.PngModel.Inflate.q_z q',
              UB.Spec.PngModel.Inflate.ob_slice (UB.Spec.PngModel.Inflate.q_ob q') 0 (UB.Spec.PngModel.Inflate.o_put
                (UB.Spec.PngModel.Inflate.q_ob q')))
    | _ => None
    end.
Proof.
  intros z s enc n. unfold ZRepro14.zr_inf_call14. fold (rt_argsW' z s enc n).
  unfold UB.Spec.PngModel.Inflate14.inflate_model14. cbv zeta.
  change (UB.Spec.PngModel.Inflate.g_state_null (rt_argsW' z s enc n) || UB.Spec.PngModel.Inflate.g_out_null (rt_argsW'
    z s enc n)
          || (UB.Spec.PngModel.Inflate.g_in_null (rt_argsW' z s enc n) && negb (UB.Spec.PngModel.Inflate.g_avail_in
            (rt_argsW' z s enc n) =? 0)))
    with false.
  cbv beta iota.
  destruct (UB.Spec.PngModel.Inflate14.inf_loop14 _ _ _) as [[q|q|q r|m|]|]; cbv beta iota; try reflexivity.
  destruct (UB.Spec.PngModel.Inflate.inf_leave _ q) as [q' r]. reflexivity.
Qed.

(* ------------------------------------------------------------------------- *)
(* The zmodel's fresh handle at zero junk                                    *)
(* ------------------------------------------------------------------------- *)

Definition s0W (iwb : Z) : inflate_state := fst (initW [] iwb).
Definition z0W (iwb : Z) : zstrm := snd (initW [] iwb).

(* by the projection only: [reflexivity] here whnf-reduces the reset itself and timed out (150 s) *)
Lemma iWx : forall ptr (p : ptr) iwb, ii_x (iW [] p iwb) = s0W iwb.
Proof. intros ptr p iwb. unfold iW, s0W. cbn [ii_x]. reflexivity. Qed.
Lemma iWz : forall ptr (p : ptr) iwb, ii_z (iW [] p iwb) = z0W iwb.
Proof. intros ptr p iwb. unfold iW, z0W. cbn [ii_z]. reflexivity. Qed.
Lemma iWw : forall ptr (p : ptr) iwb, ii_w (iW [] p iwb) = None.
Proof. intros ptr p iwb. unfold iW. cbn [ii_w]. reflexivity. Qed.

Lemma s0W_facts : forall iwb,
  is_mode (s0W iwb) = HEAD /\ is_hold (s0W iwb) = 0 /\ is_bits (s0W iwb) = 0
  /\ is_total (s0W iwb) = 0 /\ is_wrap (s0W iwb) = iwrap iwb /\ is_wbits (s0W iwb) = iwbits iwb
  /\ is_havedict (s0W iwb) = 0 /\ is_sane (s0W iwb) = 1
  /\ is_wsize (s0W iwb) = 0 /\ is_whave (s0W iwb) = 0 /\ is_wnext (s0W iwb) = 0
  /\ is_window_blk (s0W iwb) = None /\ inflateStateCheck (s0W iwb) = false /\ is_flags (s0W iwb) = -1
  /\ is_head (s0W iwb) = 0 /\ arr_len (is_window (s0W iwb)) = 0.
Proof.
  (* by the reset's computed fields, not by conversion: [reflexivity] on the folded state timed out (150 s) *)
  intros iwb. unfold s0W, initW, initW_pre, iinit_pre, inflateReset, inflateResetKeep, auxp.
  cbn -[iwrap iwbits init_u16 init_u32 init_u64 arr_init arr_make arr_len arr_get Z.pow iarr_u16_of iarr_u32_of].
  rewrite arr_len_make.
  repeat match goal with |- _ /\ _ => split end; reflexivity.
Qed.

Lemma s0W_entry : forall iwb, s_entryM (s0W iwb) = s0W iwb.
Proof.
  intros iwb. pose proof (s0W_facts iwb) as (Hm & _). unfold s_entryM. rewrite Hm.
  replace (HEAD =? TYPE) with false by (vm_compute; reflexivity). reflexivity.
Qed.

(** The per-windowBits facts, computed at each of the 18 values. *)
Lemma W_facts : forall iwb, iwb_ok iwb ->
  UB.Spec.PngModel.Inflate.inflateInit2
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.UB.Spec.PngModel.Codec.z_fresh
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.UB.Spec.PngModel.Codec.state_fresh iwb = Some (rt_zW
    iwb, rt_stW iwb)
  /\ UB.Spec.PngModel.Inflate.h_mode (UB.Spec.PngModel.Inflate.s_hdr (rt_stW iwb)) = UB.Spec.PngModel.Inflate.M_HEAD /\
    UB.Spec.PngModel.Inflate.s_hold (rt_stW iwb) = 0 /\ UB.Spec.PngModel.Inflate.s_bits (rt_stW iwb) = 0
  /\ (forall i, UB.Spec.PngModel.Inflate.t_codes (UB.Spec.PngModel.Inflate.s_tab (rt_stW iwb)) i = Base.mkCode 0 0 0)
  /\ (forall i, UB.Spec.PngModel.Inflate.w_win (UB.Spec.PngModel.Inflate.s_win (rt_stW iwb)) i = 0)
  /\ is_relb (s0W iwb) (rt_stW iwb) = true
  /\ zs_total_in (z0W iwb) = UB.Spec.PngModel.Inflate.z_tin (rt_zW iwb) /\ zs_total_out (z0W iwb) =
    UB.Spec.PngModel.Inflate.z_tout (rt_zW iwb)
  /\ zs_adler (z0W iwb) = UB.Spec.PngModel.Inflate.z_adler (rt_zW iwb) /\ zs_data_type (z0W iwb) =
    UB.Spec.PngModel.Inflate.z_dtype (rt_zW iwb)
  /\ zs_total_out (z0W iwb) = 0 /\ zs_total_in (z0W iwb) = 0 /\ 0 <= zs_adler (z0W iwb) < 2 ^ 64
  /\ zs_data_type (z0W iwb) = 0.
Proof.
  intros iwb H. apply iwb_ok_cases in H.
  repeat match goal with H : _ \/ _ |- _ => destruct H as [H|H] end; subst iwb.
  all: split; [vm_compute; reflexivity|].
  all: split; [vm_compute; reflexivity|]. all: split; [vm_compute; reflexivity|].
  all: split; [vm_compute; reflexivity|].
  all: split; [intros i; vm_compute; reflexivity|]. all: split; [intros i; vm_compute; reflexivity|].
  all: split; [vm_compute; reflexivity|].
  all: repeat split; vm_compute; first [reflexivity | discriminate].
Qed.

Lemma rt_stW_facts : forall iwb, iwb_ok iwb ->
  UB.Spec.PngModel.Inflate.h_mode (UB.Spec.PngModel.Inflate.s_hdr (rt_stW iwb)) = UB.Spec.PngModel.Inflate.M_HEAD /\
    UB.Spec.PngModel.Inflate.s_hold (rt_stW iwb) = 0 /\ UB.Spec.PngModel.Inflate.s_bits (rt_stW iwb) = 0
  /\ (forall i, code_rng (UB.Spec.PngModel.Inflate.t_codes (UB.Spec.PngModel.Inflate.s_tab (rt_stW iwb)) i)).
Proof.
  intros iwb H. pose proof (W_facts iwb H) as (_ & Rm & Rh & Rb & Rc & _).
  split; [exact Rm|]. split; [exact Rh|]. split; [exact Rb|].
  intros i. rewrite (Rc i). unfold code_rng. cbn [Base.c_op Base.c_bits Base.c_val]. lia.
Qed.

Lemma s0W_related : forall iwb, iwb_ok iwb -> is_rel (s0W iwb) (rt_stW iwb).
Proof. intros iwb H. apply is_relb_sound. exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (W_facts iwb H)))))))). Qed.

Lemma rt_q0_eqW : forall iwb enc n, iwb_ok iwb ->
  UB.Spec.PngModel.Inflate.inf_st0 (rt_argsW iwb enc n)
  = {| UB.Spec.PngModel.Inflate.q_st := rt_stW iwb; UB.Spec.PngModel.Inflate.q_z := rt_zW iwb;
       UB.Spec.PngModel.Inflate.q_br := {| ZBitsIn.br_in := Base.zlist enc; ZBitsIn.br_have :=
         OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.Spec.PngModel.Chunk.zlen enc; ZBitsIn.br_next :=
         0;
                     ZBitsIn.br_hold := 0; ZBitsIn.br_bits := 0 |};
       UB.Spec.PngModel.Inflate.q_ob := {| UB.Spec.PngModel.Inflate.o_buf := Base.zzero; UB.Spec.PngModel.Inflate.o_put
         := 0; UB.Spec.PngModel.Inflate.o_left := n |};
       UB.Spec.PngModel.Inflate.q_in :=
         OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.Spec.PngModel.Chunk.zlen enc;
         UB.Spec.PngModel.Inflate.q_out := n; UB.Spec.PngModel.Inflate.q_ret := Base.Z_OK |}.
Proof.
  intros iwb enc n H. pose proof (rt_stW_facts iwb H) as (Rm & Rh & Rb & _).
  unfold UB.Spec.PngModel.Inflate.inf_st0, rt_argsW, rt_argsW'. cbn [UB.Spec.PngModel.Inflate.g_st
    UB.Spec.PngModel.Inflate.g_z UB.Spec.PngModel.Inflate.g_inbuf UB.Spec.PngModel.Inflate.g_next_in
    UB.Spec.PngModel.Inflate.g_avail_in
    UB.Spec.PngModel.Inflate.g_outbuf UB.Spec.PngModel.Inflate.g_next_out UB.Spec.PngModel.Inflate.g_avail_out].
  rewrite Rm, Rh, Rb. reflexivity.
Qed.

Theorem entry_ctxW : forall iwb enc n, ctx_rel FL (UB.Spec.PngModel.Inflate.inf_ctx (rt_argsW iwb enc n)).
Proof. intros iwb enc n. split; reflexivity. Qed.

(* ------------------------------------------------------------------------- *)
(* Arrays                                                                    *)
(* ------------------------------------------------------------------------- *)

Lemma arr_get_of_list_allW : forall l j, 0 <= j -> arr_get (arr_of_list l) j = Base.zlist l j.
Proof.
  intros l j Hj. unfold arr_of_list, parr_of_list. rewrite (arr_get_upd l _ 0 j 0).
  unfold arr_inb. rewrite arr_len_make, arr_get_make, Z.add_0_l, Z.sub_0_r. unfold Base.zlist.
  destruct (Z.leb_spec 0 j) as [_|]; [|lia].
  destruct (Z.ltb_spec j (zlength l)) as [Hl|Hl]; cbn [andb].
  - reflexivity.
  - symmetry. apply nth_overflow. unfold zlength in Hl. lia.
Qed.

Lemma zlist_byteW : forall l, Forall (fun b => 0 <= b < 256) l -> forall j, 0 <= Base.zlist l j < 256.
Proof.
  intros l Hb j. unfold Base.zlist.
  destruct (Nat.lt_ge_cases (Z.to_nat j) (length l)) as [H|H].
  - rewrite Forall_forall in Hb. apply Hb, nth_In, H.
  - rewrite nth_overflow by exact H. lia.
Qed.

Lemma map_mod256_idW : forall l, Forall (fun b => 0 <= b < 256) l -> map (fun v => v mod 256) l = l.
Proof.
  induction l as [|b l IH]; intros H; [reflexivity|]. inversion H as [|? ? Hb Hl]; subst.
  cbn [map]. rewrite (IH Hl), Z.mod_small by lia. reflexivity.
Qed.

(* ------------------------------------------------------------------------- *)
(* The loop-entry states                                                     *)
(* ------------------------------------------------------------------------- *)

Definition w0W (iwb : Z) (enc : list Z) (n : Z) : iw := W1M (s0W iwb) (icall_of_zcall (mkZCall enc n (z0W iwb))).

Lemma izc_iW : forall ptr (p : ptr) iwb enc n, Forall (fun b => 0 <= b < 256) enc ->
  izc (iW [] p iwb) enc n = mkZCall enc n (z0W iwb).
Proof. intros ptr p iwb enc n Hb. unfold izc. rewrite map_mod256_idW by exact Hb. rewrite iWz. reflexivity. Qed.

(** The header bytes the lockstep's HEAD trip asks for: at gzip, CM 8 and FLG 0; at auto-detect, the same behind
    the magic (I3a stage 3). *)
Definition hdr_ok (iwb : Z) (F : list Z) : Prop :=
  (iwrap iwb = 6 -> nth 2 F 0 = 8 /\ nth 3 F 0 = 0)
  /\ (iwrap iwb = 7 -> nth 0 F 0 = 31 -> nth 1 F 0 = 139 -> nth 2 F 0 = 8 /\ nth 3 F 0 = 0).

Theorem entry_invW : forall iwb enc n, iwb_zga iwb ->
  Forall (fun b => 0 <= b < 256) enc -> zlength enc < rt_bud -> 0 <= n < 2 ^ 64 ->
  hdr_ok iwb enc ->
  inv (w0W iwb enc n) (UB.Spec.PngModel.Inflate.inf_st0 (rt_argsW iwb enc n)).
Proof.
  intros iwb enc n Hz Hb Hlen Hn Hgz.
  pose proof (s0W_facts iwb)
    as (Hm & Hh & Hbt & Htot & Hwr & Hwb & Hhd & Hsn & Hws & Hwh & Hwn & Hblk & _ & Hfl & Hhe & _).
  pose proof (iwb_zga_wrap iwb Hz) as Hwr56. pose proof (iwb_zga_wbits iwb Hz) as Hwbr.
  rewrite <- Hwr in Hwr56. rewrite <- Hwb in Hwbr.
  pose proof (iwb_zga_ok iwb Hz) as Hk.
  pose proof (rt_stW_facts iwb Hk) as (Rm & _ & _ & Rc).
  pose proof (W_facts iwb Hk) as (_ & _ & _ & _ & _ & Rw & _ & Z1 & Z2 & Z3 & Z4 & Z5 & Z6 & _).
  pose proof (s0W_related iwb Hk) as Hrel.
  pose proof (zlength_nonneg enc) as Hl0.
  rewrite (rt_q0_eqW iwb enc n Hk). unfold w0W, W1M. rewrite s0W_entry.
  split.
  2:{ unfold imode, UB.Spec.PngModel.Inflate.q_mode. cbn [UB.Spec.PngModel.Inflate.q_st]. rewrite Rm.
      cbn [w_s w_c w_r wset_r irset_in irset_out irset_ret ir_bits ir_next icall_of_zcall ic_input ic_next_in
           zc_input].
      split; [destruct Hwr56 as [E|[E|E]]; rewrite E; discriminate|].
      destruct Hgz as [Hg6 Hg7].
      split.
      - intros H6. rewrite Hwr in H6. destruct (Hg6 H6) as [H2 H3].
        rewrite Hbt. split; [reflexivity|]. split; [exact Hfl|].
        rewrite !arr_get_of_list_allW by lia. unfold Base.zlist. cbn [Z.add].
        split; [exact H2 | exact H3].
      - intros H7. rewrite Hwr in H7.
        rewrite Hbt. split; [reflexivity|]. split; [exact Hfl|].
        rewrite !arr_get_of_list_allW by lia. unfold Base.zlist. cbn [Z.add].
        intros M0 M1. exact (Hg7 H7 M0 M1). }
  unfold icore, iw_rel. cbv zeta.
  cbn [w_s w_c w_r wset_r irset_in irset_out irset_ret ir_hold ir_bits ir_next ir_have ir_put ir_left
       ir_in ir_out ir_ret icall_of_zcall ic_input ic_outbuf ic_total_out ic_next_in ic_avail_in ic_next_out
       ic_avail_out zc_input zc_avail_out zc_strm
       UB.Spec.PngModel.Inflate.q_st UB.Spec.PngModel.Inflate.q_br UB.Spec.PngModel.Inflate.q_ob
         UB.Spec.PngModel.Inflate.q_z UB.Spec.PngModel.Inflate.q_in UB.Spec.PngModel.Inflate.q_out
         UB.Spec.PngModel.Inflate.q_ret
       ZBitsIn.br_hold ZBitsIn.br_bits ZBitsIn.br_next ZBitsIn.br_have ZBitsIn.br_in UB.Spec.PngModel.Inflate.o_put
         UB.Spec.PngModel.Inflate.o_left UB.Spec.PngModel.Inflate.o_buf].
  split; [split; [exact (proj1 Hrel)|]|].
  - (* the registers against BR / OB *)
    rewrite arr_len_of_list.
    repeat split; try reflexivity; try lia.
    all: try (intros i Hi; apply arr_get_of_list_allW; lia).
    all: try (intros i Hi; lia).
    all: try (unfold zstrm_rel; cbn [ic_total_in ic_total_out ic_adler ic_data_type]; repeat split;
              first [assumption | (rewrite Z.mod_small; [assumption | lia])]).
  - repeat split.
    all: try first
      [ lia
      | reflexivity
      | (right; exact Hwr56)
      | (intros i Hi; split; [apply arr_get_of_list_allW; exact Hi | apply zlist_byteW; exact Hb])
      | (intros i Hi; rewrite arr_get_make; reflexivity)
      | exact Z5 | exact Htot | exact Hhd | exact Hsn
      | exact Hws | exact Hwh | exact Hwn | exact Hblk | exact Hhe
      | (intros H; exfalso; apply H; exact Hm)
      | (intros _; split; [exact Hhe | intros HF; exfalso; apply HF; exact Hfl])
      | (intros _; exact Hhe)
      | (intros _ HF; exfalso; apply HF; exact Hfl)
      | apply Rc
      | (intros i; rewrite (Rw i); lia)
      | (match goal with |- context [UB.Spec.PngModel.Inflate.w_win (UB.Spec.PngModel.Inflate.s_win (rt_stW _)) ?i] =>
        rewrite (Rw i); lia end)
      | (intros i; cbv [Base.zzero Base.zconst]; lia)
      | (cbv [Base.zzero Base.zconst]; lia)
      | (apply arr_get_of_list_allW; assumption)
      | (match goal with |- context [Base.zlist ?l ?i] => pose proof (zlist_byteW l Hb i); lia end)
      | (match goal with |- ?G => idtac "ENTRYGOAL" G; fail end) ].
Qed.

(* ------------------------------------------------------------------------- *)
(* RT's side                                                                 *)
(* ------------------------------------------------------------------------- *)

Lemma rt_sideW : forall iwb n enc out cons s' z', iwb_zga iwb ->
  Forall (fun b => 0 <= b < 256) enc -> zlength enc < rt_bud -> 0 <= n < 2 ^ 64 ->
  hdr_ok iwb enc ->
  ZRepro14.zr_inf_call14 0 (rt_stW iwb) (rt_zW iwb) enc n = Some (Base.Z_STREAM_END, cons, s', z', out) ->
  exists qf q',
    UB.Spec.PngModel.Inflate14.inf_loop14 (UB.Spec.PngModel.Inflate.inf_fuel (UB.Spec.PngModel.Inflate.inf_st0 (rt_argsW
      iwb enc n))) (UB.Spec.PngModel.Inflate.inf_ctx (rt_argsW iwb enc n))
                (UB.Spec.PngModel.Inflate.inf_st0 (rt_argsW iwb enc n)) = Some (UB.Spec.PngModel.Inflate.InfLeave qf)
    /\ UB.Spec.PngModel.Inflate.q_ret qf = Base.Z_STREAM_END
    /\ UB.Spec.PngModel.Inflate.inf_leave (UB.Spec.PngModel.Inflate.inf_ctx (rt_argsW iwb enc n)) qf = (q',
      Base.Z_STREAM_END)
    /\ out = UB.Spec.PngModel.Inflate.ob_slice (UB.Spec.PngModel.Inflate.q_ob q') 0 (UB.Spec.PngModel.Inflate.o_put
      (UB.Spec.PngModel.Inflate.q_ob q'))
    /\ cons = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.Spec.PngModel.Chunk.zlen enc -
      ZBitsIn.br_have (UB.Spec.PngModel.Inflate.q_br q').
Proof.
  intros iwb n enc out cons s' z' Hz Hb Hlen Hn Hgz Hx.
  pose proof (entry_invW iwb enc n Hz Hb Hlen Hn Hgz) as Hinv. pose proof (entry_ctxW iwb enc n) as Hc.
  rewrite (rt_callW_eq (rt_zW iwb) (rt_stW iwb) enc n) in Hx.
  change (rt_argsW' (rt_zW iwb) (rt_stW iwb) enc n) with (rt_argsW iwb enc n) in Hx.
  destruct (UB.Spec.PngModel.Inflate14.inf_loop14 _ _ _) as [[qf|qf|qf rc|m|]|] eqn:EL; cbv beta iota in Hx; try
    discriminate Hx.
  - destruct (UB.Spec.PngModel.Inflate.inf_leave _ qf) as [q' r] eqn:EV. injection Hx as Er Ec _ _ Eo.
    exists qf, q'. split; [reflexivity|]. split.
    + apply (rt_leave_ret (UB.Spec.PngModel.Inflate.inf_ctx (rt_argsW iwb enc n))). rewrite EV. exact Er.
    + split; [rewrite EV, Er; reflexivity|]. split; [exact (eq_sym Eo) | exact (eq_sym Ec)].
  - injection Hx as Er _ _ _ _. exfalso. exact (loop_ret _ _ _ _ qf rc Hc Hinv EL Er).
Qed.

(** RT's leave, whatever it did with the window (a raw end updates it, I3a stage 2): a leave that answers
    Z_STREAM_END kept the output buffer and the bit reader. *)
Lemma rt_leave_obrW : forall c q,
  snd (UB.Spec.PngModel.Inflate.inf_leave c q) = Base.Z_STREAM_END ->
  UB.Spec.PngModel.Inflate.q_ob (fst (UB.Spec.PngModel.Inflate.inf_leave c q)) = UB.Spec.PngModel.Inflate.q_ob q /\
    UB.Spec.PngModel.Inflate.q_br (fst (UB.Spec.PngModel.Inflate.inf_leave c q)) = UB.Spec.PngModel.Inflate.q_br q.
Proof.
  intros c q. unfold UB.Spec.PngModel.Inflate.inf_leave. cbv beta zeta.
  destruct (_ || _); [destruct (UB.Spec.PngModel.Inflate.uw _ _ _ _ _) as [st'|] |].
  2:{ cbn [fst snd]. intros H. vm_compute in H. discriminate H. }
  all: unfold UB.Spec.PngModel.Inflate.inf_leave_tail; cbv beta zeta; unfold UB.Spec.PngModel.Inflate.q_restore.
  all: destruct (negb _ && negb _);
    cbn [UB.Spec.PngModel.Inflate.q_br UB.Spec.PngModel.Inflate.q_ob UB.Spec.PngModel.Inflate.q_ret
      UB.Spec.PngModel.Inflate.q_st UB.Spec.PngModel.Inflate.q_z UB.Spec.PngModel.Inflate.qset_ret
      UB.Spec.PngModel.Inflate.qset_z UB.Spec.PngModel.Inflate.qset_out UB.Spec.PngModel.Inflate.qset_in
      UB.Spec.PngModel.Inflate.qset_st
         UB.Spec.PngModel.Inflate.qcheck fst snd];
    intros _; split; reflexivity.
Qed.

(* ------------------------------------------------------------------------- *)
(* The zmodel's side                                                         *)
(* ------------------------------------------------------------------------- *)

End RtBudS.
Ltac pjW :=
  cbn [w_s w_c w_r fst snd
       is_mode is_wsize is_hold is_bits is_wrap is_total is_check is_last is_flags
       iset_hold iset_bits iset_total iset_check
       ic_next_in ic_avail_in ic_outbuf ic_next_out ic_avail_out ic_total_in ic_total_out ic_adler ic_data_type ic_msg
       icset_next_in icset_avail_in icset_next_out icset_avail_out icset_total_in icset_total_out icset_adler
       icset_data_type
       ir_next ir_have ir_put ir_left ir_hold ir_bits ir_in ir_out ir_ret wset_r irset_in irset_out irset_ret
       icall_of_zcall zc_input zc_avail_out zc_strm
       zr_consumed zr_output zr_rc zret_of_icall].
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

(** The leave's tail, at ANY state [s'] (the window update's, or none): it consumes [next], writes [[0, put)] and
    keeps Z_STREAM_END. *)
Lemma leave_tail_fin : forall s' s c r, ir_ret r = Z_STREAM_END ->
  zr_consumed (snd (leave_tail Z_NO_FLUSH s' (w_c (RESTORE (mkW s c r))) (w_r (RESTORE (mkW s c r))))) = ir_next r
  /\ zr_output (snd (leave_tail Z_NO_FLUSH s' (w_c (RESTORE (mkW s c r))) (w_r (RESTORE (mkW s c r)))))
     = arr_slice (ic_outbuf c) 0 (ir_put r)
  /\ zr_rc (snd (leave_tail Z_NO_FLUSH s' (w_c (RESTORE (mkW s c r))) (w_r (RESTORE (mkW s c r)))))
     = Z_STREAM_END.
Proof.
  intros s' s c r Hr'.
  unfold leave_tail, RESTORE. cbv zeta. pjW.
  match goal with |- context [if ?b then _ else _] => destruct b end; cbv beta iota; pjW;
    rewrite ?Hr'; change (Z_STREAM_END =? Z_OK) with false; rewrite ?andb_false_r; cbv beta iota;
    (split; [reflexivity|]); (split; reflexivity).
Qed.

(** The zmodel's leave after a successful loop, at either end (ZB3Top.leave_p_fin, widened for I3a stage 2): when
    no window is asked, or the window's malloc is answered, the result consumes [next], writes [[0, put)] and
    returns Z_STREAM_END. The window's bytes and the totals do not enter these three. *)
Lemma leave_p_finG : forall ans w q,
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.UB.BridgeW.Infl.IInv.ifin w q ->
  UB.Spec.PngModel.Inflate.q_ret q = Base.Z_STREAM_END ->
  (ans <> None \/ snd (inf_leave_p ans Z_NO_FLUSH w) = None) ->
  zr_consumed (snd (fst (inf_leave_p ans Z_NO_FLUSH w))) = ir_next (w_r w)
  /\ zr_output (snd (fst (inf_leave_p ans Z_NO_FLUSH w))) = arr_slice (ic_outbuf (w_c w)) 0 (ir_put (w_r w))
  /\ zr_rc (snd (fst (inf_leave_p ans Z_NO_FLUSH w))) = Z_STREAM_END.
Proof.
  intros ans w q [Hrel _] Hret Hans.
  destruct Hrel as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hr).
  assert (Hr' : ir_ret (w_r w) = Z_STREAM_END) by (rewrite Hr, Hret; reflexivity).
  destruct w as [s c r]. cbn [w_s w_c w_r] in *.
  revert Hans. unfold inf_leave_p. cbv zeta.
  destruct (leave_need _ _ _ _); [destruct (is_window_blk _) as [bw|]; [|destruct ans as [[b g]|]] |].
  (* the denied window: asked, and no answer *)
  3:{ cbn [fst snd]. intros [H|H]; [exfalso; apply H; reflexivity | discriminate H]. }
  (* every other way ends in the tail, at a state the three facts do not read (kept abstract: unfolding the
     window's state made the Qed time out) *)
  all: intros _; cbn [fst snd]; exact (leave_tail_fin _ s c r Hr').
Qed.

(** The one call from a handle with no window, given its loop's leave state: whichever way the window is asked
    or answered, it consumes all of F, writes x and returns Z_STREAM_END. Shared by every format's top. *)
Lemma zi_step_fin : forall (ptr : Type) (i : istate ptr) F x wf qf,
  ii_w i = None -> izc_ok F (zlength x) = true ->
  (forall ans, inflate_p ivar_ref ans (ii_x i) (izc i F (zlength x)) Z_NO_FLUSH = inf_leave_p ans Z_NO_FLUSH wf) ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.UB.BridgeW.Infl.IInv.ifin wf qf ->
    UB.Spec.PngModel.Inflate.q_ret qf = Base.Z_STREAM_END ->
  ir_next (w_r wf) = zlength F ->
  arr_slice (ic_outbuf (w_c wf)) 0 (ir_put (w_r wf)) = x ->
  forall a, exists i1 msg, zi_step i F (zlength x) (Some a) = (i1, zlength F, x, Z_STREAM_END, msg).
Proof.
  intros ptr i F x wf qf Hw Hok Ep Hfin Hret Hnext Hx a.
  unfold zi_step. rewrite Hok. cbn [negb]. cbv zeta. rewrite Hw. cbv beta iota.
  rewrite (Ep None).
  destruct a as [pw jw].
  destruct (snd (inf_leave_p None Z_NO_FLUSH wf)) as [nw|] eqn:Ea; cbv beta iota.
  - rewrite (Ep (Some (IB_WINDOW, jorc jw))).
    assert (Hns : Some (IB_WINDOW, jorc jw) <> None) by discriminate.
    pose proof (leave_p_finG (Some (IB_WINDOW, jorc jw)) wf qf Hfin Hret (or_introl Hns)) as (C0 & O0 & R0).
    revert C0 O0 R0. unfold IRealS.ifin.
    destruct (fst (inf_leave_p (Some (IB_WINDOW, jorc jw)) Z_NO_FLUSH wf)) as [s1 zr]. cbn [snd].
    intros C0 O0 R0.
    exists (mkIState s1 (zr_strm zr) (ii_s i) (Some pw)), (imsg (zs_msg (zr_strm zr))).
    rewrite C0, Hnext, R0, O0, Hx. reflexivity.
  - pose proof (leave_p_finG None wf qf Hfin Hret (or_intror Ea)) as (C0 & O0 & R0).
    revert C0 O0 R0. unfold IRealS.ifin.
    destruct (fst (inf_leave_p None Z_NO_FLUSH wf)) as [s1 zr]. cbn [snd].
    intros C0 O0 R0.
    exists (mkIState s1 (zr_strm zr) (ii_s i) None), (imsg (zs_msg (zr_strm zr))).
    rewrite C0, Hnext, R0, O0, Hx. reflexivity.
Qed.

Lemma UI_s0W : forall iwb, iwb_ok iwb -> UI (s0W iwb).
Proof. intros iwb H. exact (UIW_okb [] iwb H). Qed.

Lemma zcall_ok_z0W : forall iwb enc n, iwb_ok iwb ->
  Forall (fun b => 0 <= b < 256) enc -> zlength enc < rt_bud -> 0 <= n < 2 ^ 64 ->
  zcall_ok (mkZCall enc n (z0W iwb)).
Proof.
  intros iwb enc n Hz Hb Hlen Hn. pose proof (W_facts iwb Hz) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & T1 & T2 & A & D).
  unfold zcall_ok. cbn [zc_input zc_avail_out zc_strm]. rewrite T1, T2, D.
  split; [exact Hb|]. repeat split; lia.
Qed.

Lemma WCL_s0W : forall iwb, iwb_ok iwb -> WCL (s0W iwb).
Proof.
  intros iwb Hk Hb0. pose proof (s0W_facts iwb) as (Hm & _ & _ & _ & Hwr & Hwb & _ & _ & _ & _ & _ & Hblk & _).
  split; [| split; [left; exact Hm | exact Hblk]].
  rewrite Hwr. destruct Hk as [Hz|[Hr|Ha]].
  - destruct (iwb_zg_wrap iwb Hz) as [W|W]; rewrite W; discriminate.
  - exfalso. rewrite Hwb in Hb0. pose proof (iwb_raw_wbits iwb Hr). lia.
  - rewrite (iwb_auto_wrap iwb Ha). discriminate.
Qed.

Lemma pinv_w0W : forall iwb enc n, iwb_ok iwb ->
  Forall (fun b => 0 <= b < 256) enc -> zlength enc < rt_bud -> 0 <= n < 2 ^ 64 ->
  pinv (zlength (zc_input (mkZCall enc n (z0W iwb)))) (zc_avail_out (mkZCall enc n (z0W iwb)))
    (arr_len (is_window (s0W iwb))) (zs_total_out (zc_strm (mkZCall enc n (z0W iwb))))
    (W1M (s0W iwb) (icall_of_zcall (mkZCall enc n (z0W iwb)))).
Proof.
  intros iwb enc n Hz Hb Hlen Hn.
  exact (ui_entry (s0W iwb) (mkZCall enc n (z0W iwb)) (UI_s0W iwb Hz) (zcall_ok_z0W iwb enc n Hz Hb Hlen Hn)
           (WCL_s0W iwb Hz)).
Qed.

Lemma pinvc_w0W : forall iwb enc n, iwb_ok iwb ->
  Forall (fun b => 0 <= b < 256) enc -> zlength enc < rt_bud -> 0 <= n < 2 ^ 64 ->
  UB.ZlibSpec.zmodel.InflateInvC.pinvc (zlength (zc_input (mkZCall enc n (z0W iwb)))) (zc_avail_out (mkZCall enc n (z0W iwb)))
    (arr_len (is_window (s0W iwb))) (zs_total_out (zc_strm (mkZCall enc n (z0W iwb)))) (w0W iwb enc n).
Proof.
  intros iwb enc n Hz Hb Hlen Hn.
  pose proof (pinv_w0W iwb enc n Hz Hb Hlen Hn) as ((HNI & HNO) & LR & SI & XI & _ & CI & WCl).
  pose proof (s0W_facts iwb) as (Hm0 & _ & Hbt & _).
  split; [split; assumption|]. split; [exact LR|]. split; [exact SI|]. split; [exact XI|].
  split; [| split; [exact CI | exact WCl]].
  unfold UB.ZlibSpec.zmodel.InflateInvC.bcnt, w0W, W1M. pjW. rewrite s0W_entry, Hbt. lia.
Qed.

Lemma s5_loopW : forall iwb enc n k qf, iwb_zga iwb ->
  Forall (fun b => 0 <= b < 256) enc -> zlength enc < rt_bud -> 0 <= n < 2 ^ 64 ->
  hdr_ok iwb enc ->
  UB.Spec.PngModel.Inflate14.inf_loop14 k (UB.Spec.PngModel.Inflate.inf_ctx (rt_argsW iwb enc n))
    (UB.Spec.PngModel.Inflate.inf_st0 (rt_argsW iwb enc n)) = Some (UB.Spec.PngModel.Inflate.InfLeave qf) ->
  UB.Spec.PngModel.Inflate.q_ret qf = Base.Z_STREAM_END ->
  exists wf, inf_loop ivar_ref Z_NO_FLUSH (w0W iwb enc n) = (SLeave, wf) /\
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.UB.BridgeW.Infl.IInv.ifin wf qf.
Proof.
  intros iwb enc n k qf Hz Hb Hlen Hn Hgz EL Hret.
  pose proof (entry_invW iwb enc n Hz Hb Hlen Hn Hgz) as Hinv. pose proof (entry_ctxW iwb enc n) as Hc.
  pose proof (pinvc_w0W iwb enc n (iwb_zga_ok iwb Hz) Hb Hlen Hn) as PC.
  pose proof PC as ((HNI & HNO) & _).
  assert (HF : 0 <= inf_loop_fuel (w0W iwb enc n)).
  { unfold inf_loop_fuel, w0W, W1M. pjW. pose proof (zlength_nonneg enc). lia. }
  destruct (loop_ok k _ _ (w0W iwb enc n) qf Hc Hinv EL Hret (inf_loop_fuel (w0W iwb enc n) + Z.of_nat k) ltac:(lia))
    as (wf & Ewf & Hfin).
  exists wf. split; [|exact Hfin].
  rewrite inf_loop_n_eq.
  rewrite <- (UB.BridgeM.IFuelInflT.fuel_inf_loop _ _ _ _ HNI HNO Z_NO_FLUSH (w0W iwb enc n) (Z.of_nat k) PC ltac:(lia)).
  exact Ewf.
Qed.

(** The leave state's input length, from the loop's last trip (dispatch_ok). *)
Lemma s5_leave_lenW : forall iwb enc n wf, iwb_ok iwb ->
  Forall (fun b => 0 <= b < 256) enc -> zlength enc < rt_bud -> 0 <= n < 2 ^ 64 ->
  inf_loop ivar_ref Z_NO_FLUSH (w0W iwb enc n) = (SLeave, wf) -> arr_len (ic_input (w_c wf)) = zlength enc.
Proof.
  intros iwb enc n wf Hz Hb Hlen Hn Ew.
  pose proof (pinv_w0W iwb enc n Hz Hb Hlen Hn) as PI. pose proof PI as ((HNI & HNO) & _).
  destruct (UB.R2.ZS2a.loop_answers ivar_ref Z_NO_FLUSH _ _ _ _ HNI HNO (w0W iwb enc n) PI) as (m & ym & SN & Hall & Hend).
  destruct Hend as [(yf & Ed & El) | (rc & yf & Ed & El)]; rewrite Ew in El; [| discriminate El].
  injection El as <-.
  pose proof (Hall ym (UB.R2.ZTrack.StepsN_Steps _ _ _ _ _ SN)) as Pym.
  destruct (UB.ZlibSpec.zmodel.InflateInvLoop.dispatch_ok ivar_ref Z_NO_FLUSH _ _ _ _ HNI HNO ym Pym) as (_ & AP). rewrite Ed in AP.
  destruct AP as (LRf & _). unfold LRNGq in LRf. cbv zeta in LRf. destruct LRf as (_ & LI & _).
  rewrite LI. reflexivity.
Qed.

(* ------------------------------------------------------------------------- *)
(* I3a stage 1 at zero junk                                                  *)
(* ------------------------------------------------------------------------- *)

(** I3a stages 1 and 3 together: zlib, gzip and auto-detect. *)
Theorem i3_zga_zero : forall iwb F x s' z', iwb_zga iwb ->
  Forall (fun b => 0 <= b < 256) F -> zlength F + 4 < rt_bud -> 0 <= zlength x < 2 ^ 64 ->
  hdr_ok iwb F ->
  ZRepro14.zr_inf_call14 0 (rt_stW iwb) (rt_zW iwb) F (zlength x) = Some (Base.Z_STREAM_END, zlength F, s', z', x) ->
  forall (ptr : Type) (p : ptr), OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.UB.R2W.ZS2n.zdecH (iW []
    p iwb) F x.
Proof.
  intros iwb F x s' z' Hz Hb HF4 Hx Hgz E ptr p a.
  assert (HF : zlength F < rt_bud) by (clear - rtbud_ge__ HF4; lia).
  destruct (rt_sideW iwb (zlength x) F x (zlength F) s' z' Hz Hb HF Hx Hgz E)
    as (qf & q' & EL & Hret & EV & Hout & Hcons).
  destruct (s5_loopW iwb F (zlength x) _ qf Hz Hb HF Hx Hgz EL Hret) as (wf & Ewf & Hfin).
  pose proof (s5_leave_lenW iwb F (zlength x) wf (iwb_zga_ok iwb Hz) Hb HF Hx Ewf) as Hlenin.
  pose proof (rt_leave_obrW (UB.Spec.PngModel.Inflate.inf_ctx (rt_argsW iwb F (zlength x))) qf) as Hobr.
  rewrite EV in Hobr. cbn [fst snd] in Hobr. destruct (Hobr eq_refl) as [Hob Hbr].
  pose proof Hfin as ((_ & _ & _ & Hnx & Hhv & _ & _ & Hlen & _ & Hput & _ & Hp0 & _ & _ & Harr & _) & _).
  rewrite Hbr in Hcons.
  assert (Hnext : ir_next (w_r wf) = zlength F)
    by (unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.Spec.PngModel.Chunk.zlen in Hcons; unfold
      zlength in Hcons, Hlenin |- *; lia).
  assert (Hxs : arr_slice (ic_outbuf (w_c wf)) 0 (ir_put (w_r wf)) = x).
  { rewrite Hout, Hob, (arr_rel_slice _ _ 0 (ir_put (w_r wf)) 0 (ir_put (w_r wf)) Harr) by lia.
    unfold UB.Spec.PngModel.Inflate.ob_slice. rewrite Hput. reflexivity. }
  pose proof (s0W_facts iwb) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hchk & _).
  assert (Hok : izc_ok F (zlength x) = true).
  { unfold izc_ok. apply andb_true_intro. split; [apply andb_true_intro; split|].
    - apply Z.ltb_lt. unfold zlength in HF4. clear - rtbud_ge__ HF4. lia.   (* U twin: izc_ok tests 2^64 *)
    - apply Z.leb_le. lia.
    - apply Z.ltb_lt. lia. }
  assert (Ep : forall ans, inflate_p ivar_ref ans (ii_x (iW [] p iwb)) (izc (iW [] p iwb) F (zlength x)) Z_NO_FLUSH
                           = inf_leave_p ans Z_NO_FLUSH wf).
  { intros ans. rewrite (izc_iW ptr p iwb F (zlength x) Hb), iWx.
    rewrite (UB.R2.ZS2f.inflate_p_unf ivar_ref ans (s0W iwb) (mkZCall F (zlength x) (z0W iwb)) Z_NO_FLUSH Hchk).
    rewrite (UB.R2.ZS2m.cs_W1M (s0W iwb) (mkZCall F (zlength x) (z0W iwb))).
    change (W1M (s0W iwb) (icall_of_zcall (mkZCall F (zlength x) (z0W iwb)))) with (w0W iwb F (zlength x)).
    rewrite Ewf. reflexivity. }
  exact (zi_step_fin ptr (iW [] p iwb) F x wf qf (iWw ptr p iwb) Hok Ep Hfin Hret Hnext Hxs a).
Qed.

(** Stage 1: zlib and gzip; at gzip the header bytes CM 8, FLG 0 (J1's gzip frame has them). *)
Corollary i3_zg_zero : forall iwb F x s' z', iwb_zg iwb ->
  Forall (fun b => 0 <= b < 256) F -> zlength F + 4 < rt_bud -> 0 <= zlength x < 2 ^ 64 ->
  (16 <= iwb -> nth 2 F 0 = 8 /\ nth 3 F 0 = 0) ->
  ZRepro14.zr_inf_call14 0 (rt_stW iwb) (rt_zW iwb) F (zlength x) = Some (Base.Z_STREAM_END, zlength F, s', z', x) ->
  forall (ptr : Type) (p : ptr), OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.UB.R2W.ZS2n.zdecH (iW []
    p iwb) F x.
Proof.
  intros iwb F x s' z' Hz Hb HF4 Hx Hgz16 E.
  apply (i3_zga_zero iwb F x s' z' (or_introl Hz) Hb HF4 Hx); [|exact E].
  split.
  - intros H6. apply Hgz16. destruct (Z.le_gt_cases 16 iwb) as [L|L]; [exact L|].
    rewrite (iwb_zg_zl iwb Hz L) in H6. discriminate H6.
  - intros H7. exfalso. destruct (iwb_zg_wrap iwb Hz) as [W|W]; rewrite W in H7; discriminate H7.
Qed.

(** Stage 3: auto-detect (windowBits 32, 40..47); a stream that opens with the gzip magic has CM 8, FLG 0. *)
Corollary i3_auto_zero : forall iwb F x s' z', iwb_auto iwb ->
  Forall (fun b => 0 <= b < 256) F -> zlength F + 4 < rt_bud -> 0 <= zlength x < 2 ^ 64 ->
  (nth 0 F 0 = 31 -> nth 1 F 0 = 139 -> nth 2 F 0 = 8 /\ nth 3 F 0 = 0) ->
  ZRepro14.zr_inf_call14 0 (rt_stW iwb) (rt_zW iwb) F (zlength x) = Some (Base.Z_STREAM_END, zlength F, s', z', x) ->
  forall (ptr : Type) (p : ptr), OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.UB.R2W.ZS2n.zdecH (iW []
    p iwb) F x.
Proof.
  intros iwb F x s' z' Ha Hb HF4 Hx Hmg E.
  apply (i3_zga_zero iwb F x s' z' (or_intror Ha) Hb HF4 Hx); [|exact E].
  split.
  - intros H6. exfalso. rewrite (iwb_auto_wrap iwb Ha) in H6. discriminate H6.
  - intros _. exact Hmg.
Qed.

(** I4a's two handle premises at a gzip windowBits, together: the start facts and the one call. *)
Corollary i3_gz_hstart : forall iwb F x s' z', iwb_zg iwb -> 16 <= iwb ->
  Forall (fun b => 0 <= b < 256) F -> zlength F + 4 < rt_bud -> 0 <= zlength x < 2 ^ 64 ->
  nth 2 F 0 = 8 -> nth 3 F 0 = 0 ->
  ZRepro14.zr_inf_call14 0 (rt_stW iwb) (rt_zW iwb) F (zlength x) = Some (Base.Z_STREAM_END, zlength F, s', z', x) ->
  forall (ptr : Type) (p : ptr), OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.UB.R2W.ZS2n.HStart
    (iwbits iwb) (iW [] p iwb) /\ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.UB.R2W.ZS2n.zdecH (iW []
    p iwb) F x.
Proof.
  intros iwb F x s' z' Hz H16 Hb HF4 Hx H2 H3 E ptr p. split.
  - exact (hstart_iW ptr [] p iwb Hz H16).
  - exact (i3_zg_zero iwb F x s' z' Hz Hb HF4 Hx (fun _ => conj H2 H3) E ptr p).
Qed.

End RtBudS.
