(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: relocate InflGzTmM to the zlib scripted driver library from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Z/RefInflateA_HDR.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog ZIface InflateState InflateFast InflateArms Inflate.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U Require Import InflArmLib6.
Import ListNotations.
Local Open Scope Z_scope.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.

 
Definition tm_s1 (s : inflate_state) (hold : Z) : inflate_state :=
  if hcrc_on s
  then iset_check s (icrc32_upd (is_check s) [wrap8 hold; wrap8 (Z.shiftr hold 8); wrap8 (Z.shiftr hold 16); wrap8 (Z.shiftr hold 24)])
  else s.

Lemma arm_TIME_run : forall s c r r1,
  NEEDBITS 32 (mkW s c r) = ARun tt (mkW s c r1) ->
  arm_TIME (mkW s c r) = arm_OS (mkW (iset_mode (tm_s1 s (ir_hold r1)) OS) c (irset_bits (irset_hold r1 0) 0)).
Proof.
  intros s c r r1 HN. unfold arm_TIME. rewrite abind_run, HN. cbv beta iota.
  mstep1 HOLD_eq. rewrite abind_run, gs_eq. cbv beta iota. unfold tm_s1.
  destruct (hcrc_on s).
  - unfold CRC4. mstep1 us_eq. mstep1 INITBITS_eq. mstep1 set_mode_eq. reflexivity.
  - mstep1 (@aret_eq unit). mstep1 INITBITS_eq. mstep1 set_mode_eq. reflexivity.
Qed.

Lemma arm_TIME_leave : forall s c r w1,
  NEEDBITS 32 (mkW s c r) = ALeave w1 -> arm_TIME (mkW s c r) = ALeave w1.
Proof. intros s c r w1 HN. unfold arm_TIME. rewrite abind_run, HN. reflexivity. Qed.
End FXG.
