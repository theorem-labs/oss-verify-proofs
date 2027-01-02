(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2.I3Raw — I3a stage 2: RT's one inflate call is the zmodel's one call at the fresh handle, at every raw
      windowBits of the harness (pc-inflate,           ;        I3a)

    [i3_raw_zero]: at windowBits [iwb] in -15..-8 (wrap 0, window -iwb), when RT's [zr_inf_call] from RT's
    inflateInit2(iwb) decodes all of F to x and returns Z_STREAM_END, the zmodel's one call at the fresh handle
    [iW [] p iwb] (ZL2/I3Init) consumes all of F, writes x and returns Z_STREAM_END, at every window answer.
    - The lockstep starts after HEAD. At wrap 0 the zmodel's HEAD is a trip of its own (mode := TYPEDO), while RT's
      HEAD falls through into TYPEDO in the same step: [rt_head_raw] (RT's loop from HEAD is its loop from TYPEDO)
      and [dispatch_w0R] (the zmodel's first trip).
    - The raw end skips CHECK's accounting, so the leave asks for the window when output was written; BridgeW's
      widened [ifin] and [ZL2.I3Top.zi_step_fin] take either answer. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.Prog
  ubsan_halts.ZlibSpec.zmodel.ZIface ubsan_halts.ZlibSpec.zmodel.InflateState ubsan_halts.ZlibSpec.zmodel.Inflate
  ubsan_halts.ZlibSpec.zmodel.InflateArms ubsan_halts.ZlibSpec.zmodel.HarnessFacts
  ubsan_halts.ZlibSpec.zmodel.InflateInv Core.ZlibSpec.zmodel.InflateInvCall Core.ZlibSpec.zmodel.InflateInvApi
  ubsan_halts.ZlibSpec.zmodel.InflateInvW.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZlibSpec.zmodel.InflateInvC
  Core.ZlibSpec.zmodel.InflateInvLoop.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Spec.PngModel.Base Core.Spec.PngModel.Chunk
  Core.Spec.PngModel.ZBitsIn Core.Spec.PngModel.Inflate Core.Spec.PngModel.Codec.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZRepro.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZRepro14.   (* [14] *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.BridgeM.IRelArr
  Core.BridgeM.IRelInfl Core.BridgeM.IFuelInfl Core.BridgeM.S5IFields.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.BridgeM.IRelInfl14.   (* [14] *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.BridgeM.IFuelInflT.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.BridgeW.Infl.IInv
  Core.BridgeW.Infl.ILoop Core.BridgeW.Infl.ITopExit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.GzI.IRealS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.R2.ZRun Core.R2.ZS2Defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.R2.ZS2a Core.R2.ZS2f Core.R2.ZS2m
  Core.R2.ZTrack.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.R2W.ZS2n Core.R2W.ZW0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.I3Init Core.ZL2.I3Top.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.


(* ------------------------------------------------------------------------- *)
(* HEAD at wrap 0                                                            *)
(* ------------------------------------------------------------------------- *)

(** RT: HEAD at wrap 0 is TYPEDO's step, so the loop from HEAD is the loop from TYPEDO. *)
Lemma rt_head_raw : forall c q k,
  Core.Spec.PngModel.Inflate.h_mode (Core.Spec.PngModel.Inflate.s_hdr (Core.Spec.PngModel.Inflate.q_st q)) =
    Core.Spec.PngModel.Inflate.M_HEAD -> Core.Spec.PngModel.Inflate.h_wrap (Core.Spec.PngModel.Inflate.s_hdr
    (Core.Spec.PngModel.Inflate.q_st q)) = 0 ->
  Core.Spec.PngModel.Inflate14.inf_loop14 k c q = Core.Spec.PngModel.Inflate14.inf_loop14 k c
    (Core.Spec.PngModel.Inflate.qmode q Core.Spec.PngModel.Inflate.M_TYPEDO).
Proof.
  intros c q [|k] Hm Hw; [reflexivity|].
  assert (E : Core.Spec.PngModel.Inflate14.inf_step14 c q = Core.Spec.PngModel.Inflate14.inf_step14 c
    (Core.Spec.PngModel.Inflate.qmode q Core.Spec.PngModel.Inflate.M_TYPEDO)).
  { unfold Core.Spec.PngModel.Inflate14.inf_step14.
    replace (Core.Spec.PngModel.Inflate.q_mode (Core.Spec.PngModel.Inflate.qmode q Core.Spec.PngModel.Inflate.M_TYPEDO))
      with Core.Spec.PngModel.Inflate.M_TYPEDO by reflexivity.
    replace (Core.Spec.PngModel.Inflate.q_mode q) with Core.Spec.PngModel.Inflate.M_HEAD by (unfold
      Core.Spec.PngModel.Inflate.q_mode; rewrite Hm; reflexivity).
    unfold Core.Spec.PngModel.Inflate14.inf_HEAD14. cbv zeta. rewrite Hw. reflexivity. }
  rewrite !Core.Spec.PngModel.Inflate14.inf_loop14_S, E. reflexivity.
Qed.

(** The zmodel: HEAD at wrap 0 is one trip that sets TYPEDO. *)
Lemma dispatch_head_raw : forall s c r, is_mode s = HEAD -> is_wrap s = 0 ->
  dispatch ivar_ref Z_NO_FLUSH (mkW s c r) = ARun tt (mkW (iset_mode s TYPEDO) c r).
Proof.
  intros s c r Hm Hw.
  rewrite (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.R2W.ZW0.dispatch_HEAD ivar_ref Z_NO_FLUSH (mkW
    s c r) Hm).
  unfold arm_HEAD, abind, gs. cbn [w_s]. rewrite Hw. reflexivity.
Qed.

(** The zmodel's state after that trip, in W1M's form. *)
Definition w1R (iwb : Z) (enc : list Z) (n : Z) : iw :=
  W1M (iset_mode (s0W iwb) TYPEDO) (icall_of_zcall (mkZCall enc n (z0W iwb))).

Lemma s1R_entry : forall iwb, s_entryM (iset_mode (s0W iwb) TYPEDO) = iset_mode (s0W iwb) TYPEDO.
Proof.
  intros iwb. unfold s_entryM.
  replace (is_mode (iset_mode (s0W iwb) TYPEDO) =? TYPE) with false by reflexivity. reflexivity.
Qed.

Lemma dispatch_w0R : forall iwb enc n, iwb_raw iwb ->
  dispatch ivar_ref Z_NO_FLUSH (w0W iwb enc n) = ARun tt (w1R iwb enc n).
Proof.
  intros iwb enc n Hr. pose proof (s0W_facts iwb) as (Hm & _ & _ & _ & Hwr & _).
  unfold w0W, W1M. rewrite s0W_entry.
  rewrite dispatch_head_raw by (first [exact Hm | rewrite Hwr; exact (iwb_raw_wrap iwb Hr)]).
  unfold w1R, W1M. rewrite s1R_entry. autorewrite with s5i_mode. reflexivity.
Qed.

(** The two TYPEDO states are related, computed at each of the 8 raw windowBits. *)
Lemma W_factsR : forall iwb, iwb_raw iwb ->
  is_relb (iset_mode (s0W iwb) TYPEDO) (Core.Spec.PngModel.Inflate.set_mode (rt_stW iwb)
    Core.Spec.PngModel.Inflate.M_TYPEDO) = true.
Proof.
  intros iwb H. unfold iwb_raw in H.
  assert (C : iwb = -15 \/ iwb = -14 \/ iwb = -13 \/ iwb = -12 \/ iwb = -11 \/ iwb = -10 \/ iwb = -9 \/ iwb = -8)
    by lia.
  repeat match goal with H : _ \/ _ |- _ => destruct H as [H|H] end; subst iwb; vm_compute; reflexivity.
Qed.

(* ------------------------------------------------------------------------- *)
(* The entry after HEAD                                                      *)
(* ------------------------------------------------------------------------- *)

Theorem entry_invR : forall iwb enc n, iwb_raw iwb ->
  Forall (fun b => 0 <= b < 256) enc -> zlength enc < 2 ^ 32 -> 0 <= n < 2 ^ 31 ->
  inv (w1R iwb enc n) (Core.Spec.PngModel.Inflate.qmode (Core.Spec.PngModel.Inflate.inf_st0 (rt_argsW iwb enc n))
    Core.Spec.PngModel.Inflate.M_TYPEDO).
Proof.
  intros iwb enc n Hr Hb Hlen Hn.
  assert (Hk : iwb_ok iwb) by (right; left; exact Hr).
  pose proof (s0W_facts iwb)
    as (Hm & Hh & Hbt & Htot & Hwr & Hwb & Hhd & Hsn & Hws & Hwh & Hwn & Hblk & _ & Hfl & Hhe & _).
  pose proof (iwb_raw_wrap iwb Hr) as Hw0. pose proof (iwb_raw_wbits iwb Hr) as (_ & Hwbr).
  rewrite <- Hwr in Hw0. rewrite <- Hwb in Hwbr.
  pose proof (rt_stW_facts iwb Hk) as (Rm & _ & _ & Rc).
  pose proof (W_facts iwb Hk) as (_ & _ & _ & _ & _ & Rw & _ & Z1 & Z2 & Z3 & Z4 & Z5 & _).
  pose proof (is_relb_sound _ _ (W_factsR iwb Hr)) as Hrel.
  pose proof (zlength_nonneg enc) as Hl0.
  rewrite (rt_q0_eqW iwb enc n Hk). unfold w1R, W1M. rewrite s1R_entry.
  split.
  2:{ unfold imode, Core.Spec.PngModel.Inflate.q_mode. cbn [Core.Spec.PngModel.Inflate.q_st
    Core.Spec.PngModel.Inflate.qmode Core.Spec.PngModel.Inflate.qset_st Core.Spec.PngModel.Inflate.set_mode
    Core.Spec.PngModel.Inflate.s_hdr Core.Spec.PngModel.Inflate.h_mode]. exact I. }
  unfold icore, iw_rel. cbv zeta.
  cbn [w_s w_c w_r wset_r irset_in irset_out irset_ret ir_hold ir_bits ir_next ir_have ir_put ir_left
       ir_in ir_out ir_ret icall_of_zcall ic_input ic_outbuf ic_total_out ic_next_in ic_avail_in ic_next_out
       ic_avail_out zc_input zc_avail_out zc_strm
       Core.Spec.PngModel.Inflate.q_st Core.Spec.PngModel.Inflate.q_br Core.Spec.PngModel.Inflate.q_ob
         Core.Spec.PngModel.Inflate.q_z Core.Spec.PngModel.Inflate.q_in Core.Spec.PngModel.Inflate.q_out
         Core.Spec.PngModel.Inflate.q_ret Core.Spec.PngModel.Inflate.qmode Core.Spec.PngModel.Inflate.qset_st
       ZBitsIn.br_hold ZBitsIn.br_bits ZBitsIn.br_next ZBitsIn.br_have ZBitsIn.br_in Core.Spec.PngModel.Inflate.o_put
         Core.Spec.PngModel.Inflate.o_left Core.Spec.PngModel.Inflate.o_buf].
  autorewrite with s5i_mode.
  split; [split; [exact (proj1 Hrel)|]|].
  - (* the registers against BR / OB *)
    rewrite arr_len_of_list.
    repeat split; try reflexivity; try lia.
    all: try (intros i Hi; apply arr_get_of_list_allW; lia).
    all: try (intros i Hi; lia).
    all: try (unfold zstrm_rel; cbn [ic_total_in ic_total_out ic_adler ic_data_type]; repeat split; assumption).
  - cbn [Core.Spec.PngModel.Inflate.set_mode Core.Spec.PngModel.Inflate.s_hdr Core.Spec.PngModel.Inflate.s_win
    Core.Spec.PngModel.Inflate.s_cur Core.Spec.PngModel.Inflate.s_tab Core.Spec.PngModel.Inflate.s_bld
    Core.Spec.PngModel.Inflate.s_hold Core.Spec.PngModel.Inflate.s_bits].
    repeat split.
    all: try first
      [ lia
      | reflexivity
      | (left; exact Hw0)
      | (intros i Hi; split; [apply arr_get_of_list_allW; exact Hi | apply zlist_byteW; exact Hb])
      | (intros i Hi; rewrite arr_get_make; reflexivity)
      | exact Z5 | exact Htot | exact Hhd | exact Hsn
      | exact Hws | exact Hwh | exact Hwn | exact Hblk | exact Hhe
      | (intros _ HW; exfalso; rewrite Hw0 in HW; discriminate HW)
      | (intros HW; exfalso; rewrite Hw0 in HW; discriminate HW)
      | apply Rc
      | (intros i; rewrite (Rw i); lia)
      | (rewrite Rw; lia)
      | (intros i; cbv [Base.zzero Base.zconst]; lia)
      | (cbv [Base.zzero Base.zconst]; lia)
      | (apply arr_get_of_list_allW; assumption)
      | (match goal with |- context [Base.zlist ?l ?i] => pose proof (zlist_byteW l Hb i); lia end)
      | (match goal with |- ?G => idtac "ENTRYGOALR" G; fail end) ].
Qed.

(* ------------------------------------------------------------------------- *)
(* RT's side and the loops                                                   *)
(* ------------------------------------------------------------------------- *)

Lemma rt_q0_raw : forall iwb enc n, iwb_raw iwb ->
  Core.Spec.PngModel.Inflate.h_mode (Core.Spec.PngModel.Inflate.s_hdr (Core.Spec.PngModel.Inflate.q_st
    (Core.Spec.PngModel.Inflate.inf_st0 (rt_argsW iwb enc n)))) = Core.Spec.PngModel.Inflate.M_HEAD
  /\ Core.Spec.PngModel.Inflate.h_wrap (Core.Spec.PngModel.Inflate.s_hdr (Core.Spec.PngModel.Inflate.q_st
    (Core.Spec.PngModel.Inflate.inf_st0 (rt_argsW iwb enc n)))) = 0.
Proof.
  intros iwb enc n Hr. assert (Hk : iwb_ok iwb) by (right; left; exact Hr).
  rewrite (rt_q0_eqW iwb enc n Hk). cbn [Core.Spec.PngModel.Inflate.q_st].
  pose proof (rt_stW_facts iwb Hk) as (Rm & _). split; [exact Rm|].
  pose proof (s0W_related iwb Hk) as ((Hh & _) & _).
  pose proof (s0W_facts iwb) as (_ & _ & _ & _ & Hwr & _).
  unfold hdr_rel in Hh. pose proof (iwb_raw_wrap iwb Hr) as Hw0.
  destruct Hh as (_ & _ & Hw & _). rewrite <- Hw, Hwr. exact Hw0.
Qed.

Lemma rt_sideR : forall iwb n enc out cons s' z', iwb_raw iwb ->
  Forall (fun b => 0 <= b < 256) enc -> zlength enc < 2 ^ 32 -> 0 <= n < 2 ^ 31 ->
  ZRepro14.zr_inf_call14 0 (rt_stW iwb) (rt_zW iwb) enc n = Some (Base.Z_STREAM_END, cons, s', z', out) ->
  exists qf q',
    Core.Spec.PngModel.Inflate14.inf_loop14 (Core.Spec.PngModel.Inflate.inf_fuel (Core.Spec.PngModel.Inflate.inf_st0
      (rt_argsW iwb enc n))) (Core.Spec.PngModel.Inflate.inf_ctx (rt_argsW iwb enc n))
                (Core.Spec.PngModel.Inflate.inf_st0 (rt_argsW iwb enc n)) = Some (Core.Spec.PngModel.Inflate.InfLeave
                  qf)
    /\ Core.Spec.PngModel.Inflate.q_ret qf = Base.Z_STREAM_END
    /\ Core.Spec.PngModel.Inflate.inf_leave (Core.Spec.PngModel.Inflate.inf_ctx (rt_argsW iwb enc n)) qf = (q',
      Base.Z_STREAM_END)
    /\ out = Core.Spec.PngModel.Inflate.ob_slice (Core.Spec.PngModel.Inflate.q_ob q') 0
      (Core.Spec.PngModel.Inflate.o_put (Core.Spec.PngModel.Inflate.q_ob q'))
    /\ cons = Chunk.zlen enc - ZBitsIn.br_have (Core.Spec.PngModel.Inflate.q_br q').
Proof.
  intros iwb n enc out cons s' z' Hr Hb Hlen Hn Hx.
  pose proof (entry_invR iwb enc n Hr Hb Hlen Hn) as Hinv. pose proof (entry_ctxW iwb enc n) as Hc.
  pose proof (rt_q0_raw iwb enc n Hr) as (Hm0 & Hw0).
  rewrite (rt_callW_eq (rt_zW iwb) (rt_stW iwb) enc n) in Hx.
  change (rt_argsW' (rt_zW iwb) (rt_stW iwb) enc n) with (rt_argsW iwb enc n) in Hx.
  destruct (Core.Spec.PngModel.Inflate14.inf_loop14 _ _ _) as [[qf|qf|qf rc|m|]|] eqn:EL; cbv beta iota in Hx; try
    discriminate Hx.
  - destruct (Core.Spec.PngModel.Inflate.inf_leave _ qf) as [q' r] eqn:EV. injection Hx as Er Ec _ _ Eo.
    exists qf, q'. split; [reflexivity|]. split.
    + apply (rt_leave_ret (Core.Spec.PngModel.Inflate.inf_ctx (rt_argsW iwb enc n))). rewrite EV. exact Er.
    + split; [rewrite EV, Er; reflexivity|]. split; [exact (eq_sym Eo) | exact (eq_sym Ec)].
  - injection Hx as Er _ _ _ _. exfalso.
    rewrite (rt_head_raw _ _ _ Hm0 Hw0) in EL.
    exact (loop_ret _ _ _ _ qf rc Hc Hinv EL Er).
Qed.

Lemma s5_loopR : forall iwb enc n k qf, iwb_raw iwb ->
  Forall (fun b => 0 <= b < 256) enc -> zlength enc < 2 ^ 32 -> 0 <= n < 2 ^ 31 ->
  Core.Spec.PngModel.Inflate14.inf_loop14 k (Core.Spec.PngModel.Inflate.inf_ctx (rt_argsW iwb enc n))
    (Core.Spec.PngModel.Inflate.inf_st0 (rt_argsW iwb enc n)) = Some (Core.Spec.PngModel.Inflate.InfLeave qf) ->
  Core.Spec.PngModel.Inflate.q_ret qf = Base.Z_STREAM_END ->
  exists wf, inf_loop ivar_ref Z_NO_FLUSH (w0W iwb enc n) = (SLeave, wf) /\ Core.BridgeW.Infl.IInv.ifin wf qf.
Proof.
  intros iwb enc n k qf Hr Hb Hlen Hn EL Hret.
  assert (Hk : iwb_ok iwb) by (right; left; exact Hr).
  pose proof (rt_q0_raw iwb enc n Hr) as (Hm0 & Hw0).
  rewrite (rt_head_raw _ _ _ Hm0 Hw0) in EL.
  pose proof (entry_invR iwb enc n Hr Hb Hlen Hn) as Hinv. pose proof (entry_ctxW iwb enc n) as Hc.
  pose proof (pinvc_w0W iwb enc n Hk Hb Hlen Hn) as PC.
  pose proof PC as ((HNI & HNO) & _).
  assert (HF : 0 <= inf_loop_fuel (w0W iwb enc n)).
  { unfold inf_loop_fuel, w0W, W1M. pjW. pose proof (zlength_nonneg enc). lia. }
  destruct (loop_ok k _ _ (w1R iwb enc n) qf Hc Hinv EL Hret (inf_loop_fuel (w0W iwb enc n) + Z.of_nat k)
              ltac:(lia)) as (wf & Ewf & Hfin).
  exists wf. split; [|exact Hfin].
  rewrite inf_loop_n_eq.
  rewrite <- (IFuelInflT.fuel_inf_loop _ _ _ _ HNI HNO Z_NO_FLUSH (w0W iwb enc n) (Z.of_nat k + 1) PC ltac:(lia)).
  unfold inf_loop_n. rewrite iterZ_step by lia. cbv beta.
  rewrite (dispatch_w0R iwb enc n Hr). cbv iota.
  replace (inf_loop_fuel (w0W iwb enc n) + (Z.of_nat k + 1) - 1) with (inf_loop_fuel (w0W iwb enc n) + Z.of_nat k)
    by lia.
  exact Ewf.
Qed.

(* ------------------------------------------------------------------------- *)
(* I3a stage 2 at zero junk                                                  *)
(* ------------------------------------------------------------------------- *)

Theorem i3_raw_zero : forall iwb F x s' z', iwb_raw iwb ->
  Forall (fun b => 0 <= b < 256) F -> zlength F + 4 < 2 ^ 32 -> 0 <= zlength x < 2 ^ 31 ->
  ZRepro14.zr_inf_call14 0 (rt_stW iwb) (rt_zW iwb) F (zlength x) = Some (Base.Z_STREAM_END, zlength F, s', z', x) ->
  forall (ptr : Type) (p : ptr), Core.R2W.ZS2n.zdecH (iW [] p iwb) F x.
Proof.
  intros iwb F x s' z' Hr Hb HF4 Hx E ptr p a.
  assert (Hk : iwb_ok iwb) by (right; left; exact Hr).
  assert (HF : zlength F < 2 ^ 32) by (clear - HF4; lia).
  destruct (rt_sideR iwb (zlength x) F x (zlength F) s' z' Hr Hb HF Hx E)
    as (qf & q' & EL & Hret & EV & Hout & Hcons).
  destruct (s5_loopR iwb F (zlength x) _ qf Hr Hb HF Hx EL Hret) as (wf & Ewf & Hfin).
  pose proof (s5_leave_lenW iwb F (zlength x) wf Hk Hb HF Hx Ewf) as Hlenin.
  pose proof (rt_leave_obrW (Core.Spec.PngModel.Inflate.inf_ctx (rt_argsW iwb F (zlength x))) qf) as Hobr.
  rewrite EV in Hobr. cbn [fst snd] in Hobr. destruct (Hobr eq_refl) as [Hob Hbr].
  pose proof Hfin as ((_ & _ & _ & Hnx & Hhv & _ & _ & Hlen & _ & Hput & _ & Hp0 & _ & _ & Harr & _) & _).
  rewrite Hbr in Hcons.
  assert (Hnext : ir_next (w_r wf) = zlength F)
    by (unfold Chunk.zlen in Hcons; unfold zlength in Hcons, Hlenin |- *; lia).
  assert (Hxs : arr_slice (ic_outbuf (w_c wf)) 0 (ir_put (w_r wf)) = x).
  { rewrite Hout, Hob, (arr_rel_slice _ _ 0 (ir_put (w_r wf)) 0 (ir_put (w_r wf)) Harr) by lia.
    unfold Core.Spec.PngModel.Inflate.ob_slice. rewrite Hput. reflexivity. }
  pose proof (s0W_facts iwb) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hchk & _).
  assert (Hok : izc_ok F (zlength x) = true).
  { unfold izc_ok. apply andb_true_intro. split; [apply andb_true_intro; split|].
    - apply Z.ltb_lt. exact HF4.
    - apply Z.leb_le. lia.
    - apply Z.ltb_lt. lia. }
  assert (Ep : forall ans, inflate_p ivar_ref ans (ii_x (iW [] p iwb)) (izc (iW [] p iwb) F (zlength x)) Z_NO_FLUSH
                           = inf_leave_p ans Z_NO_FLUSH wf).
  { intros ans. rewrite (izc_iW ptr p iwb F (zlength x) Hb), iWx.
    rewrite (Core.R2W.ZS2f.inflate_p_unf ivar_ref ans (s0W iwb) (mkZCall F (zlength x) (z0W iwb)) Z_NO_FLUSH Hchk).
    rewrite (Core.R2W.ZS2m.cs_W1M (s0W iwb) (mkZCall F (zlength x) (z0W iwb))).
    change (W1M (s0W iwb) (icall_of_zcall (mkZCall F (zlength x) (z0W iwb)))) with (w0W iwb F (zlength x)).
    rewrite Ewf. reflexivity. }
  exact (zi_step_fin ptr (iW [] p iwb) F x wf qf (iWw ptr p iwb) Hok Ep Hfin Hret Hnext Hxs a).
Qed.
