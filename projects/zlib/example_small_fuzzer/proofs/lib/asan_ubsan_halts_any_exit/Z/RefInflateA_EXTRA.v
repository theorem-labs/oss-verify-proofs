(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the binaries of zlib/example_small_fuzzer. *)

From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require RefInflateA_HCRC.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require RefInflateA_NAME.
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith.
From Stdlib Require Import NArith.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
From Stdlib Require Import Bool.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZPropExecP.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZSeqExecP.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import SymEx2Expr.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZChecksum.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZChkAdl.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import MemRel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ItableMem.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require InffastCtx.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z.InffastCtx.ISLayout.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import InffastMem.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import InffastCtx.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import AdlerModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import FillWinModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require ZSeqExecP.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z.ZSeqExecP.BvAux.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefUpdWin1.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require RefInflateRel.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z.RefInflateInit1.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefInflateKZ.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefCrc32_run.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefInflateRel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefInflateCtx.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefInflateLoop.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefInflateArmLib.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefInflateArmLib2.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z.RefInflateA_HCRC.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z.RefInflateA_NAME.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZProg.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import InflateState.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import InflateFast.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Inflate.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z.InflateArms.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import Inflate.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import DeflateLz.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Definition ex_copy (s : inflate_state) (r : iregs) : Z :=
  if ir_have r <? is_length s then ir_have r else is_length s.
(* [comment removed for export] *)
Definition ex_s2 (s : inflate_state) (c : icall) (r : iregs) (copy : Z) : inflate_state :=
  if copy =? 0 then s else iset_length (nl_s1 s c r copy) (wrap32 (is_length s - copy)).
Definition ex_r2 (r : iregs) (copy : Z) : iregs :=
  if copy =? 0 then r else nl_r2 r copy.
(* [comment removed for export] *)
Definition ex_s3 (s2 : inflate_state) : inflate_state := iset_mode (iset_length s2 0) NAME.

Lemma arm_EXTRA_off : forall s c r, Z.land (is_flags s) 1024 = 0 ->
  arm_EXTRA (mkW s c r) = arm_NAME (mkW (ex_s3 s) c r).
Proof.
  intros s c r H. unfold arm_EXTRA. mstep1 (@gs_eq inflate_state). rewrite H. cbn [Z.eqb negb].
  mstep1 (@aret_eq bool). mstep1 us_eq. mstep1 set_mode_eq. reflexivity.
Qed.

Lemma arm_EXTRA_on : forall s c r, Z.land (is_flags s) 1024 <> 0 ->
  arm_EXTRA (mkW s c r) =
    let copy := ex_copy s r in
    if negb (is_length (ex_s2 s c r copy) =? 0) then ALeave (mkW (ex_s2 s c r copy) c (ex_r2 r copy))
    else arm_NAME (mkW (ex_s3 (ex_s2 s c r copy)) c (ex_r2 r copy)).
Proof.
  intros s c r H. unfold arm_EXTRA. mstep1 (@gs_eq inflate_state). rewrite (proj2 (Z.eqb_neq _ _) H). cbn [negb].
  rewrite abind_run. rewrite abind_run. rewrite (@gr_eq iregs). cbv beta iota.
  fold (ex_copy s r). cbv zeta. unfold ex_s2, ex_r2.
  destruct (ex_copy s r =? 0); cbn [negb].
  - mstep1 (@aret_eq unit). mstep1 (@gs_eq inflate_state).
    destruct (is_length s =? 0); cbn [negb]; rewrite aret_eq; cbv beta iota; [| rewrite aleave_eq; reflexivity].
    mstep1 us_eq. mstep1 set_mode_eq. reflexivity.
  - rewrite abind_run. rewrite abind_run.
    assert (E1 : (if hcrc_on s then crc_input (ex_copy s r) else aret tt) (mkW s c r) = ARun tt (mkW (nl_s1 s c r (ex_copy s r)) c r)).
    { unfold nl_s1. destruct (hcrc_on s); [reflexivity | rewrite aret_eq; reflexivity]. }
    rewrite E1. mstep1 ur_eq. rewrite us_eq. cbv beta iota. fold (nl_r2 r (ex_copy s r)).
    mstep1 (@gs_eq inflate_state).
    pose proof (nl_s1_facts s c r (ex_copy s r)) as (_ & _ & _ & _ & _).
    replace (is_length (nl_s1 s c r (ex_copy s r))) with (is_length s) by (unfold nl_s1; destruct (hcrc_on s); reflexivity).
    cbn [is_length iset_length].
    destruct (wrap32 (is_length s - ex_copy s r) =? 0); cbn [negb]; rewrite aret_eq; cbv beta iota; [| rewrite aleave_eq; reflexivity].
    mstep1 us_eq. mstep1 set_mode_eq. reflexivity.
Qed.

Lemma ex_copy_facts : forall s r, 0 <= is_length s -> 0 <= ir_have r ->
  0 <= ex_copy s r <= ir_have r /\ ex_copy s r <= is_length s /\ (ex_copy s r = 0 <-> is_length s = 0 \/ ir_have r = 0).
Proof. intros s r Hl Hh. unfold ex_copy. destruct (Z.ltb_spec (ir_have r) (is_length s)); lia. Qed.

(* [comment removed for export] *)
Lemma ex_s2_facts : forall s c r copy,
  is_mode (ex_s2 s c r copy) = is_mode s /\ is_flags (ex_s2 s c r copy) = is_flags s /\ is_wrap (ex_s2 s c r copy) = is_wrap s
  /\ is_head (ex_s2 s c r copy) = is_head s
  /\ is_lens (ex_s2 s c r copy) = is_lens s /\ is_work (ex_s2 s c r copy) = is_work s /\ is_codes (ex_s2 s c r copy) = is_codes s
  /\ is_window (ex_s2 s c r copy) = is_window s /\ is_window_blk (ex_s2 s c r copy) = is_window_blk s
  /\ is_wsize (ex_s2 s c r copy) = is_wsize s /\ is_self_blk (ex_s2 s c r copy) = is_self_blk s /\ is_wbits (ex_s2 s c r copy) = is_wbits s.
Proof.
  intros s c r copy. unfold ex_s2, nl_s1. destruct (copy =? 0); [repeat split; reflexivity|]. destruct (hcrc_on s); repeat split; reflexivity.
Qed.

Lemma iset_length_length : forall s a b, iset_length (iset_length s a) b = iset_length s b.
Proof. intros s a b. destruct s; reflexivity. Qed.

Section ArmEXTRA.
  Variable arm_ok : Z -> iw -> bool.
  Hypothesis OK_EXTRA : forall flush w, is_mode (w_s w) = EXTRA -> arm_ok flush w = true -> leave_okb (w_s w) = true.
  (* [comment removed for export] *)
  Hypothesis OK_EXTRA_NAME : forall flush s c r r', is_mode s = EXTRA -> arm_ok flush (mkW s c r) = true ->
    arm_ok flush (mkW (iset_mode (iset_length s 0) NAME) c r') = true.
  Hypothesis OK_EXTRA_NAMEc : forall flush s c r ck r', is_mode s = EXTRA -> hcrc_on s = true -> arm_ok flush (mkW s c r) = true ->
    arm_ok flush (mkW (iset_mode (iset_length (iset_check s ck) 0) NAME) c r') = true.

  Lemma leave_okb_s2 : forall s c r copy, leave_okb s = true -> leave_okb (ex_s2 s c r copy) = true.
  Proof.
    intros s c r copy H. unfold ex_s2, nl_s1. destruct (copy =? 0); [exact H|].
    rewrite hcrc_on_eq. destruct (Z.eqb_spec (Z.land (is_flags s) 512) 0) as [E|E]; cbn [negb andb]; [exact H|].
    destruct (Z.land (is_wrap s) 4 =? 0); cbn [negb andb]; [exact H|].
    unfold leave_okb in *. cbn [is_wrap is_flags is_check iset_length iset_check].
    destruct (Z.eqb_spec (is_flags s) 0) as [F|F]; [exfalso; apply E; rewrite F; reflexivity|]. cbn [negb]. rewrite Bool.orb_true_r. reflexivity.
  Qed.
End ArmEXTRA.
