(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: relocate InflGzOsMp to the zlib scripted driver library from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Z/RefInflateA_HDR.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog ZIface InflateState InflateFast InflateArms Inflate.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.J6P Require Import InflArmLib6p.
Import ListNotations.
Local Open Scope Z_scope.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.

 
Definition os_s1 (s : inflate_state) (hold : Z) : inflate_state :=
  if hcrc_on s then iset_check s (icrc32_upd (is_check s) [wrap8 hold; wrap8 (Z.shiftr hold 8)]) else s.

Lemma os_s1_facts : forall s h,
  is_wrap (os_s1 s h) = is_wrap s /\ is_wbits (os_s1 s h) = is_wbits s /\ is_flags (os_s1 s h) = is_flags s
  /\ is_mode (os_s1 s h) = is_mode s /\ is_havedict (os_s1 s h) = is_havedict s /\ is_back (os_s1 s h) = is_back s
  /\ is_head (os_s1 s h) = is_head s /\ is_length (os_s1 s h) = is_length s
  /\ is_self_blk (os_s1 s h) = is_self_blk s /\ is_window_blk (os_s1 s h) = is_window_blk s.
Proof. intros s h. unfold os_s1. destruct (hcrc_on s); repeat split; reflexivity. Qed.

Lemma arm_OS_run : forall s c r r1,
  NEEDBITS 16 (mkW s c r) = ARun tt (mkW s c r1) ->
  arm_OS (mkW s c r) = arm_EXLEN (mkW (iset_mode (os_s1 s (ir_hold r1)) EXLEN) c (irset_bits (irset_hold r1 0) 0)).
Proof.
  intros s c r r1 HN. unfold arm_OS. rewrite abind_run, HN. cbv beta iota.
  mstep1 HOLD_eq. rewrite abind_run, gs_eq. cbv beta iota. unfold os_s1.
  destruct (hcrc_on s).
  - unfold CRC2. mstep1 us_eq. mstep1 INITBITS_eq. mstep1 set_mode_eq. reflexivity.
  - mstep1 (@aret_eq unit). mstep1 INITBITS_eq. mstep1 set_mode_eq. reflexivity.
Qed.

Lemma arm_OS_leave : forall s c r w1,
  NEEDBITS 16 (mkW s c r) = ALeave w1 -> arm_OS (mkW s c r) = ALeave w1.
Proof. intros s c r w1 HN. unfold arm_OS. rewrite abind_run, HN. reflexivity. Qed.
End FXG.
