(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* R2W twin of             (md5                                 ), pc-inflate           , I4a; module paths only *)
(** * R2.Z5Call — one inflate call of the ref machine against the slow machine's (pc-inflate,           ; Z1's 5c)

    [ZCm]: two calls' arguments, equal outside msg.
    [start_DD]: two [DDb]-related states and [ZCm]-related calls start their loops [DDm]-related.
    [call_rel5] / [den_rel5]: inflate_p (resp. inflate_den) of the two machines from there either both stop by a return
    of the same code, or ask the same window and give [OUT]-related results. *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.Prog
  ubsan_halts.ZlibSpec.zmodel.ZIface ubsan_halts.ZlibSpec.zmodel.InflateState ubsan_halts.ZlibSpec.zmodel.Inftrees
  ubsan_halts.ZlibSpec.zmodel.InflateFast ubsan_halts.ZlibSpec.zmodel.InflateArms ubsan_halts.ZlibSpec.zmodel.Inflate
  ubsan_halts.ZlibSpec.zmodel.HarnessFacts Core.ZlibSpec.zmodel.InflateGarb ubsan_halts.ZlibSpec.zmodel.InflateInv
  Core.ZlibSpec.zmodel.InflateInvKit Core.ZlibSpec.zmodel.InflateInvLoop.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.GzI.IRealS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.R2W.ZS2Defs Core.R2W.ZS2f
  Core.R2W.Z5Loop.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.R2.ZSem Core.R2.Z5Dead
  Core.R2.Z5Dead2 Core.R2.Z5Leave.
Import ListNotations.
Local Open Scope Z_scope.

Definition ZCm (z1 z2 : ZCall) : Prop :=
  zc_input z1 = zc_input z2 /\ zc_avail_out z1 = zc_avail_out z2 /\ zsm (zc_strm z1) = zsm (zc_strm z2).

Lemma start_DD : forall s1 s2 zc1 zc2, DDb s1 s2 -> ZCm zc1 zc2 -> DDm (call_start s1 zc1) (call_start s2 zc2).
Proof.
  intros s1 s2 [in1 ao1 z1] [in2 ao2 z2] (E3 & Eh & Eb) (Ei & Ea & Ez).
  cbn [zc_input zc_avail_out zc_strm] in Ei, Ea, Ez. subst in2 ao2.
  destruct z1 as [za1 zb1 zc1 zd1 ze1], z2 as [za2 zb2 zc2 zd2 ze2].
  unfold zsm in Ez. cbn [zs_total_in zs_total_out zs_adler zs_data_type] in Ez.
  injection Ez; intros; subst.
  (* destruct of the states names its variables after the fields, which shadows the projections: reduce them with
     Z5Leave's [pred], whose names were bound where nothing shadowed them *)
  destruct (dead_cases (is_mode s1)) as [Hd|[Hd|[Hd|[Hd|Hd]]]]; rewrite Hd in E3;
  destruct s1, s2; cbv [dsD mL mLE mLO mNONE mALL d_len d_off d_ext] in E3; wred in E3;
  revert Hd Eh Eb; pred; intros Hd Eh Eb; injection E3; intros; subst.
  all: unfold DDm, EQD, call_start, LOAD, icall_of_zcall, dcl; wred0; split_conds; wred0; try rewrite Hd;
       repeat split; reflexivity.
Qed.

Section Call.
  Variables (NIr NOr WNr TOTr NIs NOs WNs TOTs : Z).
  Hypothesis NIr32 : 0 <= NIr < 2 ^ 32.
  Hypothesis NOr32 : 0 <= NOr < 2 ^ 32.
  Hypothesis NIs32 : 0 <= NIs < 2 ^ 32.
  Hypothesis NOs32 : 0 <= NOs < 2 ^ 32.
  Hypothesis WNr15 : WNr <= 32768.

  Theorem call_rel5 : forall ans sr ss zcr zcs,
    inflateStateCheck sr = false -> inflateStateCheck ss = false -> DDb sr ss -> ZCm zcr zcs ->
    pinv NIr NOr WNr TOTr (call_start sr zcr) -> pinv NIs NOs WNs TOTs (call_start ss zcs) ->
    (exists rc yr ys, inf_loop ivar_ref Z_NO_FLUSH (call_start sr zcr) = (SRet rc, yr)
                      /\ inf_loop ivar_slow Z_NO_FLUSH (call_start ss zcs) = (SRet rc, ys))
    \/ (snd (inflate_p ivar_ref ans sr zcr Z_NO_FLUSH) = snd (inflate_p ivar_slow ans ss zcs Z_NO_FLUSH)
        /\ OUT (fst (inflate_p ivar_ref ans sr zcr Z_NO_FLUSH)) (fst (inflate_p ivar_slow ans ss zcs Z_NO_FLUSH))).
  Proof.
    intros ans sr ss zcr zcs Cr Cs D Z Pr Ps.
    rewrite (inflate_p_unf ivar_ref ans sr zcr Z_NO_FLUSH Cr), (inflate_p_unf ivar_slow ans ss zcs Z_NO_FLUSH Cs).
    destruct (loops_rel NIr NOr WNr TOTr NIs NOs WNs TOTs NIr32 NOr32 NIs32 NOs32 WNr15 _ _ Pr Ps (start_DD _ _ _ _ D Z))
      as [(yr & ys & vr & vs & Er & Es & Dy & _) | (rc & yr & ys & Er & Es & Dy)].
    - right. rewrite Er, Es. cbv beta iota. exact (leave_rel ans Z_NO_FLUSH yr ys Dy).
    - left. exists rc, yr, ys. split; [exact Er | exact Es].
  Qed.

  Lemma inflate_den_unf5 : forall iv s zc fl, inflateStateCheck s = false ->
    inflate_den iv s zc fl =
      let '(stop, w) := inf_loop iv fl (call_start s zc) in
      match stop with
      | SRet rc => (w_s w, zret_of_icall (w_c w) rc)
      | SLeave => let '(s', c') := lv_preI w in (iset_mode s' MEM, zret_of_icall c' Z_MEM_ERROR)
      end.
  Proof. intros iv s zc fl H. unfold inflate_den. rewrite H. reflexivity. Qed.

  Theorem den_rel5 : forall sr ss zcr zcs,
    inflateStateCheck sr = false -> inflateStateCheck ss = false -> DDb sr ss -> ZCm zcr zcs ->
    pinv NIr NOr WNr TOTr (call_start sr zcr) -> pinv NIs NOs WNs TOTs (call_start ss zcs) ->
    (exists rc yr ys, inf_loop ivar_ref Z_NO_FLUSH (call_start sr zcr) = (SRet rc, yr)
                      /\ inf_loop ivar_slow Z_NO_FLUSH (call_start ss zcs) = (SRet rc, ys))
    \/ OUT (inflate_den ivar_ref sr zcr Z_NO_FLUSH) (inflate_den ivar_slow ss zcs Z_NO_FLUSH).
  Proof.
    intros sr ss zcr zcs Cr Cs D Z Pr Ps.
    rewrite (inflate_den_unf5 ivar_ref sr zcr Z_NO_FLUSH Cr), (inflate_den_unf5 ivar_slow ss zcs Z_NO_FLUSH Cs).
    destruct (loops_rel NIr NOr WNr TOTr NIs NOs WNs TOTs NIr32 NOr32 NIs32 NOs32 WNr15 _ _ Pr Ps (start_DD _ _ _ _ D Z))
      as [(yr & ys & vr & vs & Er & Es & Dy & _) | (rc & yr & ys & Er & Es & Dy)].
    - right. rewrite Er, Es. cbv beta iota. exact (den_rel yr ys Dy).
    - left. exists rc, yr, ys. split; [exact Er | exact Es].
  Qed.
End Call.
