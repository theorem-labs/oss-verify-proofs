(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*                           (round B of the 1.4 top, the DICT total_in ripple,           s3): rt14 REPLACE; zlib 1.4's
   DICT arm writes total_in before it returns Z_NEED_DICT (InflateTin.tinR, InflatePad.inf_loop_pad_ex).  Edits marked [14]. *)
(*                    (HNE-2, both builds; image-free): InflateResultOk.infl_result_ok_gen from UIc / WCL instead of the
   dsl carrier CAR. Its proof reads only CAR's first two conjuncts (UIc of the head-erased state, WCL); gzio's zri
   carries UI / WCL / bits <= 39 (smodS), not CAR's wbits <= 15 (false at ivar_ref's zlib branch, which stores len up
   to 23 before the size check). The proof is infl_result_ok_gen's word for word, only its first line changed. NEW. *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.Prog
  ubsan_halts.ZlibSpec.zmodel.ZIface ubsan_halts.ZlibSpec.zmodel.InflateState ubsan_halts.ZlibSpec.zmodel.Inftrees
  ubsan_halts.ZlibSpec.zmodel.InflateFast ubsan_halts.ZlibSpec.zmodel.InflateArms ubsan_halts.ZlibSpec.zmodel.Inflate
  ubsan_halts.ZlibSpec.zmodel.InflateInv ubsan_halts.ZlibSpec.zmodel.InflateInvW Core.ZlibSpec.zmodel.InflateInvC
  Core.ZlibSpec.zmodel.InflateInvCall Core.ZlibSpec.zmodel.InflateInvApi Core.ZlibSpec.zmodel.InflateInvRun
  Core.ZlibSpec.zmodel.InflateRc ubsan_halts.ZlibSpec.zmodel.HarnessFacts Core.ZlibSpec.zmodel.InflateLeave.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZlibSpec.zmodel.InflateCarDef
  Core.ZlibSpec.zmodel.InflateCall Core.ZlibSpec.zmodel.InflatePHead Core.ZlibSpec.zmodel.InflatePad
  Core.ZlibSpec.zmodel.InflateTin Core.ZlibSpec.zmodel.InfcCall Core.ZlibSpec.zmodel.InfcLoop
  Core.ZlibSpec.zmodel.InflateIeqFrame Core.ZlibSpec.zmodel.InflateIeq16.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZlibSpec.zmodel.InflateResultOk.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache.

Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

Theorem infl_result_ok_uic : forall iv ans s zc fl,
  UIc (iset_head s 0) -> WCL s -> zcall_ok zc -> zlength (zc_input zc) + 4 < 2 ^ 32 ->
  let rM := snd (fst (inflate_p iv ans s zc fl)) in
  0 <= zs_total_in (zr_strm rM) < 2^64 /\ 0 <= zs_total_out (zr_strm rM) < 2^64 /\ 0 <= zs_adler (zr_strm rM) < 2^64
  /\ -2^31 <= zs_data_type (zr_strm rM) < 2^31 /\ -2^31 <= zr_rc rM < 2^31
  /\ Forall (fun b => 0 <= b < 256) (zr_output rM)
  /\ (zs_msg (zr_strm rM) = zs_msg (zc_strm zc) \/ 10 <= zs_msg (zr_strm rM) <= 27).
Proof.
  intros iv ans s zc fl U WC ZC N4. cbv zeta.
  (* the head-erased state: the result's z_stream is the same *)
  pose proof (InflatePHead.inflate_p_head iv ans s zc fl 0) as H.
  replace (snd (fst (inflate_p iv ans s zc fl))) with (snd (fst (inflate_p iv ans (iset_head s 0) zc fl)))
    by (rewrite H; destruct (inflate_p iv ans s zc fl) as [[? ?] ?]; reflexivity).
  set (t := iset_head s 0) in *. assert (UT : UIc t) by exact U. assert (WT : WCL t) by exact WC.
  clearbody t. clear H U WC s.
  pose proof ZC as (Bin & Lin & Bao & Bti & Bto & Bad & Bdt).
  destruct (inflateStateCheck t) eqn:Hc.
  { (* a stream error: the call's own z_stream *)
    unfold inflate_p. rewrite Hc. unfold zret_of_icall, zstrm_of_icall, icall_of_zcall.
    cbn [fst snd zr_strm zr_rc zr_output zs_total_in zs_total_out zs_adler zs_data_type zs_msg
         ic_input ic_next_in ic_avail_in ic_outbuf ic_next_out ic_avail_out ic_total_in ic_total_out ic_adler ic_data_type ic_msg].
    split; [exact Bti|]. split; [exact Bto|]. split; [exact Bad|]. split; [exact Bdt|].
    split; [unfold Z_STREAM_ERROR; lia|]. split; [| left; reflexivity].
    apply (slice_bytes _ 0); [intros i Hi; lia | lia | lia | lia]. }
  rewrite (InflateCall.inflate_p_W1M iv ans t zc fl Hc).
  set (c0 := icall_of_zcall zc).
  pose proof (zcall_NI zc ZC) as HNI. pose proof (zcall_NO zc ZC) as HNO.
  assert (HNI4 : 0 <= zlength (zc_input zc) + 4 < 2 ^ 32) by lia.
  pose proof (InfcCall.entryc t zc UT ZC N4 WT) as PI. fold c0 in PI.
  assert (HB : RB (wpad (W1M t c0))) by (left; reflexivity).
  pose proof (InfcLoop.inf_loop_exit iv fl _ _ _ _ HNI4 HNO _ PI) as X.
  pose proof (InfcLoop.inf_loop_rcc iv fl _ _ _ _ HNI4 HNO _ PI HB) as RC.
  assert (M0 : mok (zs_msg (zc_strm zc)) (w_c (W1M t c0))) by (left; reflexivity).
  pose proof (inf_loop_msg (zs_msg (zc_strm zc)) iv fl (W1M t c0) M0) as MS. unfold mok in MS.
  (* [14]                            InflatePad.inf_loop_pad_ex (zlib 1.4 DICT total_in): the padded exit record is
     the plain one but for total_in; the leave reads it exactly (Etq), a return's range is
     InflateTin.inf_loop_tin_range's (Ttin) *)
  destruct (InflatePad.inf_loop_pad_ex iv fl (W1M t c0)) as (tq & EQ0 & Etq).
  pose proof (InflateTin.inf_loop_tin_range iv fl (W1M t c0) Bti) as Ttin.
  rewrite EQ0 in X, RC. cbv zeta in X, RC. cbn [fst snd] in X, RC.
  destruct (inf_loop iv fl (W1M t c0)) as [stop [s' c' r']]. cbn [snd w_c] in X, RC, MS. cbn [fst snd w_c] in Etq.
  cbn [snd] in Ttin.
  rewrite InflatePad.tin_set_eq, InflatePad.wpad_eq in X, RC. cbn [w_s w_c w_r] in X, RC.
  destruct X as (LR & _ & _ & _ & _). apply LRNGq_iff in LR. destruct LR as (_ & CI & RI & _ & _).
  unfold CINV, InflatePad.padc in CI.
  cbn [ic_input ic_next_in ic_avail_in ic_outbuf ic_next_out ic_avail_out ic_total_in ic_total_out ic_adler ic_data_type ic_msg
       icset_next_in icset_input icset_total_in] in CI.
  destruct CI as (_ & ClNO & _ & _ & _ & Cno & Cao & Cnao & _ & Coutb & Cti & Cto & Cad & Cdt).
  unfold RINV, InflatePad.padr in RI.
  cbn [ir_next ir_have ir_put ir_left ir_hold ir_bits ir_in ir_out ir_ret irset_in irset_next] in RI.
  destruct RI as (_ & _ & _ & Rpt & Rlf & Rpl & _ & Rout & Rol & Rbits & _).
  destruct stop as [|rc].
  - (* the leave *)
    rewrite (Etq ltac:(discriminate)) in Cti.
    unfold retw, InflatePad.padr in RC. cbn [w_r ir_ret irset_in irset_next] in RC.
    destruct (leave_p_facts ans fl s' c' r' (zc_avail_out zc) ltac:(lia) ClNO Coutb Cti Cto Cad Cdt Rpt Rlf Rpl Rout Rol Rbits RC)
      as (L1 & L2 & L3 & L4 & L5 & L6 & L7).
    split; [exact L1|]. split; [exact L2|]. split; [exact L3|]. split; [exact L4|]. split; [exact L5|]. split; [exact L6|].
    rewrite L7. exact MS.
  - (* a return: the loop's call record *)
    unfold zret_of_icall, zstrm_of_icall.
    cbn [fst snd zr_strm zr_rc zr_output zs_total_in zs_total_out zs_adler zs_data_type zs_msg w_c].
    split; [exact Ttin|]. split; [exact Cto|]. split; [exact Cad|]. split; [exact Cdt|].
    split; [destruct RC as [E|[E|E]]; rewrite E; unfold Z_NEED_DICT, Z_MEM_ERROR, Z_STREAM_ERROR; lia|].
    split; [apply (slice_bytes _ (zc_avail_out zc)); [exact Coutb | lia | lia | lia]|].
    exact MS.
Qed.
