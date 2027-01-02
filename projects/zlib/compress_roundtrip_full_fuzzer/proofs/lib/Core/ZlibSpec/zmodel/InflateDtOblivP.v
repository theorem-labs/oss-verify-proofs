(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * spec/zmodel/InflateDtOblivP: inflate_p does not read the call's data_type (       ,           ; HNE-2, both
    builds). With the stream's data_type replaced by any [d] ([zcdt]), inflate_p gives the same state and the same
    window ask, and the same result up to the result stream's data_type ([zrdt] forgets it). inf_leave's
    leave_tail writes data_type from the state, so most exits agree on it too; the exits before the tail (the state
    check, a SRet from the loop, a denied window) hand the input's back. The loop part is
    InflateDtObliv.kD_dispatch, iterated as InflatePadOblivLoop iterates kQ_dispatch. NEW. *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.Prog
  ubsan_halts.ZlibSpec.zmodel.ZIface ubsan_halts.ZlibSpec.zmodel.InflateState ubsan_halts.ZlibSpec.zmodel.Inftrees
  ubsan_halts.ZlibSpec.zmodel.InflateFast ubsan_halts.ZlibSpec.zmodel.InflateArms ubsan_halts.ZlibSpec.zmodel.Inflate
  Core.ZlibSpec.zmodel.InflateGarb ubsan_halts.ZlibSpec.zmodel.HarnessFacts Core.ZlibSpec.zmodel.InflateDtObliv.
Import ListNotations.
Local Open Scope Z_scope.

Section DtP.
Variable d : Z.
Variable iv : ivariant.

Definition zsdt0 (z : zstrm) : zstrm := mkZS (zs_total_in z) (zs_total_out z) (zs_adler z) 0 (zs_msg z).
Definition zrdt (z : ZRet) : ZRet := mkZRet (zr_consumed z) (zr_output z) (zsdt0 (zr_strm z)) (zr_rc z).
Definition zcdt (zc : ZCall) : ZCall :=
  mkZCall (zc_input zc) (zc_avail_out zc)
          (mkZS (zs_total_in (zc_strm zc)) (zs_total_out (zc_strm zc)) (zs_adler (zc_strm zc)) d (zs_msg (zc_strm zc))).

Lemma iterK_dt : forall flush n w,
  iterK_nat n (gstep iv flush) (sdt d w)
  = match iterK_nat n (gstep iv flush) w with inl w' => inl (sdt d w') | inr (st, w') => inr (st, sdt d w') end.
Proof.
  intros flush n. induction n as [|n IH]; intros w; [reflexivity|].
  rewrite !iterK_gstep_S. rewrite (kD_dispatch d iv flush w).
  destruct (dispatch iv flush w) as [u w'|w'|rc w']; cbn [fdt]; [apply IH | reflexivity | reflexivity].
Qed.

Theorem inf_loop_dt : forall flush w,
  inf_loop iv flush (sdt d w) = (fst (inf_loop iv flush w), sdt d (snd (inf_loop iv flush w))).
Proof.
  intros flush w. rewrite !inf_loop_iter. change (gfuel (sdt d w)) with (gfuel w).
  rewrite (iterK_dt flush). destruct (iterK_nat _ _ w) as [w'|[st w']]; reflexivity.
Qed.

Lemma zrdt_icall : forall c rc, zrdt (zret_of_icall (cdt d c) rc) = zrdt (zret_of_icall c rc).
Proof. intros [? ? ? ? ? ? ? ? ? ? ?] rc. reflexivity. Qed.

Local Lemma leave_tail_dt : forall flush s c r, leave_tail flush s (cdt d c) r = leave_tail flush s c r.
Proof.
  intros flush s [c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10] r. unfold leave_tail.
  cbn [cdt icset_data_type icset_total_in icset_total_out icset_adler ic_input ic_next_in ic_avail_in ic_outbuf
       ic_next_out ic_avail_out ic_total_in ic_total_out ic_adler ic_data_type ic_msg].
  destruct (negb (Z.land _ 4 =? 0) && negb (_ =? 0)); reflexivity.
Qed.

Local Lemma RESTORE_dt : forall w, RESTORE (sdt d w) = sdt d (RESTORE w).
Proof. intros [s [? ? ? ? ? ? ? ? ? ? ?] r]. reflexivity. Qed.

Lemma leave_dt : forall ans flush w,
  let r := inf_leave_p ans flush w in let r' := inf_leave_p ans flush (sdt d w) in
  fst (fst r') = fst (fst r) /\ zrdt (snd (fst r')) = zrdt (snd (fst r)) /\ snd r' = snd r.
Proof.
  intros ans flush w. unfold inf_leave_p. rewrite RESTORE_dt. destruct (RESTORE w) as [s c r]. cbn [sdt w_s w_c w_r].
  change (leave_need flush s (cdt d c) r) with (leave_need flush s c r).
  change (ic_outbuf (cdt d c)) with (ic_outbuf c). change (ic_next_out (cdt d c)) with (ic_next_out c).
  change (ic_avail_out (cdt d c)) with (ic_avail_out c).
  destruct (leave_need flush s c r); [destruct (is_window_blk s); [|destruct ans as [[b g]|]]|]; cbn [fst snd];
    rewrite ?leave_tail_dt; repeat split.
Qed.

Theorem inflate_p_dt : forall ans s zc flush,
  let r := inflate_p iv ans s zc flush in let r' := inflate_p iv ans s (zcdt zc) flush in
  fst (fst r') = fst (fst r) /\ zrdt (snd (fst r')) = zrdt (snd (fst r)) /\ snd r' = snd r.
Proof.
  intros ans s zc flush. cbv zeta. unfold inflate_p.
  change (icall_of_zcall (zcdt zc)) with (cdt d (icall_of_zcall zc)).
  destruct (inflateStateCheck s); [cbn [fst snd]; split; [reflexivity | split; [apply zrdt_icall | reflexivity]]|].
  set (s1 := if is_mode s =? TYPE then iset_mode s TYPEDO else s).
  set (c := icall_of_zcall zc).
  assert (E : (let w := LOAD (mkW s1 (cdt d c) (mkIR 0 0 0 0 0 0 0 0 Z_OK)) in
               wset_r w (irset_ret (irset_out (irset_in (w_r w) (ir_have (w_r w))) (ir_left (w_r w))) Z_OK))
              = sdt d (let w := LOAD (mkW s1 c (mkIR 0 0 0 0 0 0 0 0 Z_OK)) in
                       wset_r w (irset_ret (irset_out (irset_in (w_r w) (ir_have (w_r w))) (ir_left (w_r w))) Z_OK))).
  { destruct c as [? ? ? ? ? ? ? ? ? ? ?]. reflexivity. }
  cbv zeta in E |- *. rewrite E. rewrite inf_loop_dt.
  destruct (inf_loop iv flush _) as [stop w2]. cbn [fst snd].
  destruct stop as [|rc].
  - exact (leave_dt ans flush w2).
  - cbn [fst snd sdt w_s w_c]. split; [reflexivity | split; [apply zrdt_icall | reflexivity]].
Qed.

End DtP.
