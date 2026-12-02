(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: comments removed. *)
(* Modified by Theorem Labs, 2026-11: relocate InfcFastOk to the zlib scripted driver library from projects/zlib/example_flush_fuzzer/proofs/lib/example_flush_fuzzer_ubsan/J6S/InffastFastOk.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import
  Prog ZIface InflateState Inftrees InflateFast InflateArms Inflate InflateGarbBase InflateGarbFast InflateGarb.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import InflateInv InflateInvRun InflateInvTab InflateInvDec InfcKit
  InflateInvFastA InflateInvFastB InfcFast InfcArms1 InfcArms3 InfcArms4.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import InflateInvC.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

 
Lemma lcons_nonneg : forall s h, 0 <= lcons s h.
Proof.
  intros s h. unfold lcons. cbv zeta. destruct (is_linkop _);
    [match goal with |- 0 <= code_bits ?a + code_bits ?b => pose proof (code_bits_bound a); pose proof (code_bits_bound b) end
    |match goal with |- 0 <= code_bits ?a => pose proof (code_bits_bound a) end]; lia.
Qed.

Lemma DEBT_LEN : forall NI NO WN TOT0 s c r, pinvc NI NO WN TOT0 (mkW s c r) -> is_mode s = LEN -> DEBT (mkW s c r).
Proof.
  intros NI NO WN TOT0 s c r PI Hm.
  pose (w := mkW s c r). change (mkW s c r) with w in PI |- *. change s with (w_s w) in Hm. clearbody w. clear s c r.
   
  destruct w as [s c r]. destruct PI as (_ & _ & _ & _ & BI & _). unfold bcnt in BI. cbn [w_r] in BI.
  unfold DEBT. cbn [w_s w_r]. intros h' Hh' M. pose proof (lcons_nonneg s h'). lia.
Qed.

 
Theorem fastok : forall (NI NO WN TOT0 : Z) s c r,
  pinvc NI NO WN TOT0 (mkW s c r) -> is_mode s = LEN -> 6 <= ir_have r -> 258 <= ir_left r -> ir_bits r < 8 ->
  gFAST (mkW s c r) = true /\ pinvc NI NO WN TOT0 (LOAD (inflate_fast (RESTORE (mkW s c r))))
  /\ ir_bits (w_r (LOAD (inflate_fast (RESTORE (mkW s c r))))) < 8.
Proof.
  

  intros NI NO WN TOT0 s c r PI Hm H6 H258 H8.
  pose proof PI as ([NI32 NO32] & _).
  assert (FC : fastcond ivar_ref (w_r (mkW s c r)) = true).
  { unfold fastcond. cbn [w_r iv_fast ivar_ref].
    rewrite (proj2 (Z.leb_le _ _) H6), (proj2 (Z.leb_le _ _) H258), (proj2 (Z.ltb_lt _ _) H8). reflexivity. }
  destruct (fast_ok ivar_ref NI NO WN TOT0 NO32 (mkW s c r) PI Hm FC (DEBT_LEN NI NO WN TOT0 s c r PI Hm)) as (G & P & B & _).
  split; [exact G|]. split; [exact P | exact B].
Qed.
