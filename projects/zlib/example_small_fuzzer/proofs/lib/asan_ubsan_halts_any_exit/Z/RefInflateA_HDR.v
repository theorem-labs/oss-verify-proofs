(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the binaries of zlib/example_small_fuzzer. *)

From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require RefInflateA_HCRC.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require RefInflateA_NAME.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require RefInflateA_EXTRA.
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
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z.RefInflateA_EXTRA.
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
Definition hcrc2 (s : inflate_state) (hold : Z) : inflate_state :=
  if hcrc_on s then iset_check s (icrc32_upd (is_check s) [wrap8 hold; wrap8 (Z.shiftr hold 8)]) else s.
Definition hcrc4 (s : inflate_state) (hold : Z) : inflate_state :=
  if hcrc_on s then iset_check s (icrc32_upd (is_check s) [wrap8 hold; wrap8 (Z.shiftr hold 8); wrap8 (Z.shiftr hold 16); wrap8 (Z.shiftr hold 24)]) else s.
(* [comment removed for export] *)
Definition r00 (r1 : iregs) : iregs := irset_bits (irset_hold r1 0) 0.

Lemma hcrc_on_length : forall s l, hcrc_on (iset_length s l) = hcrc_on s. Proof. reflexivity. Qed.

Lemma arm_TIME_eq : forall s c r,
  arm_TIME (mkW s c r) =
    match NEEDBITS 32 (mkW s c r) with
    | ARun _ (mkW s1 c1 r1) => arm_OS (mkW (iset_mode (hcrc4 s1 (ir_hold r1)) OS) c1 (r00 r1))
    | ALeave w1 => ALeave w1
    | ARet rc w1 => ARet rc w1
    end.
Proof.
  intros s c r. unfold arm_TIME. rewrite abind_run. destruct (NEEDBITS 32 (mkW s c r)) as [[] [s1 c1 r1] | w1 | rc w1]; try reflexivity.
  mstep1 HOLD_eq. mstep1 (@gs_eq inflate_state). unfold hcrc4. rewrite abind_run.
  destruct (hcrc_on s1); [unfold CRC4; rewrite us_eq | rewrite aret_eq]; cbv beta iota; mstep1 INITBITS_eq; mstep1 set_mode_eq; reflexivity.
Qed.

Lemma arm_OS_eq : forall s c r,
  arm_OS (mkW s c r) =
    match NEEDBITS 16 (mkW s c r) with
    | ARun _ (mkW s1 c1 r1) => arm_EXLEN (mkW (iset_mode (hcrc2 s1 (ir_hold r1)) EXLEN) c1 (r00 r1))
    | ALeave w1 => ALeave w1
    | ARet rc w1 => ARet rc w1
    end.
Proof.
  intros s c r. unfold arm_OS. rewrite abind_run. destruct (NEEDBITS 16 (mkW s c r)) as [[] [s1 c1 r1] | w1 | rc w1]; try reflexivity.
  mstep1 HOLD_eq. mstep1 (@gs_eq inflate_state). unfold hcrc2. rewrite abind_run.
  destruct (hcrc_on s1); [unfold CRC2; rewrite us_eq | rewrite aret_eq]; cbv beta iota; mstep1 INITBITS_eq; mstep1 set_mode_eq; reflexivity.
Qed.

Lemma arm_EXLEN_off : forall s c r, Z.land (is_flags s) 1024 = 0 ->
  arm_EXLEN (mkW s c r) = arm_NAME (mkW (ex_s3 (iset_mode s EXTRA)) c r).
Proof.
  intros s c r H. unfold arm_EXLEN. mstep1 (@gs_eq inflate_state). rewrite H. cbn [Z.eqb negb].
  mstep1 (@aret_eq unit). mstep1 set_mode_eq. apply arm_EXTRA_off. exact H.
Qed.

Lemma arm_EXLEN_on : forall s c r, Z.land (is_flags s) 1024 <> 0 ->
  arm_EXLEN (mkW s c r) =
    match NEEDBITS 16 (mkW s c r) with
    | ARun _ (mkW s1 c1 r1) => arm_EXTRA (mkW (iset_mode (hcrc2 (iset_length s1 (wrap32 (ir_hold r1))) (ir_hold r1)) EXTRA) c1 (r00 r1))
    | ALeave w1 => ALeave w1
    | ARet rc w1 => ARet rc w1
    end.
Proof.
  intros s c r H. unfold arm_EXLEN. mstep1 (@gs_eq inflate_state). rewrite (proj2 (Z.eqb_neq _ _) H). cbn [negb].
  rewrite abind_run. rewrite abind_run.
  destruct (NEEDBITS 16 (mkW s c r)) as [[] [s1 c1 r1] | w1 | rc w1] eqn:HN; try reflexivity.
  assert (Es : s1 = s).
  { unfold NEEDBITS in HN. clear H. revert s c r HN. generalize 8%nat as k. induction k as [|k IH]; intros s c r HN.
    - cbn in HN. unfold aret in HN. congruence.
    - rewrite NEEDBITS_k_S in HN. destruct (ir_bits r <? 16); [| congruence]. destruct (ir_have r =? 0); [congruence | exact (IH _ _ _ HN)]. }
  subst s1.
  mstep1 HOLD_eq. mstep1 us_eq. unfold hcrc2. rewrite hcrc_on_length. rewrite abind_run.
  destruct (hcrc_on s); [unfold CRC2; rewrite us_eq | rewrite aret_eq]; cbv beta iota; rewrite INITBITS_eq; cbv beta iota; mstep1 set_mode_eq; reflexivity.
Qed.

(* [comment removed for export] *)
Lemma NEEDBITS_k_run : forall k n s c r s1 c1 r1,
  NEEDBITS_k k n (mkW s c r) = ARun tt (mkW s1 c1 r1) -> s1 = s /\ c1 = c.
Proof.
  induction k as [|k IH]; intros n s c r s1 c1 r1 HN.
  - cbn in HN. unfold aret in HN. split; congruence.
  - rewrite NEEDBITS_k_S in HN. destruct (ir_bits r <? n); [| split; congruence]. destruct (ir_have r =? 0); [congruence | exact (IH _ _ _ _ _ _ _ HN)].
Qed.

(* [comment removed for export] *)
Lemma iset_mode_mode : forall s a b, iset_mode (iset_mode s a) b = iset_mode s b.
Proof. intros s a b. destruct s; reflexivity. Qed.
Lemma iset_length_mode : forall s a l, iset_length (iset_mode s a) l = iset_mode (iset_length s l) a.
Proof. intros s a l. destruct s; reflexivity. Qed.
Lemma ex_s3_mode : forall s a, ex_s3 (iset_mode s a) = ex_s3 s.
Proof. intros s a. unfold ex_s3. rewrite iset_length_mode, iset_mode_mode. reflexivity. Qed.

(* [comment removed for export] *)
Lemma hcrc2_facts : forall s h,
  is_mode (hcrc2 s h) = is_mode s /\ is_flags (hcrc2 s h) = is_flags s /\ is_wrap (hcrc2 s h) = is_wrap s
  /\ is_head (hcrc2 s h) = is_head s /\ is_length (hcrc2 s h) = is_length s
  /\ is_lens (hcrc2 s h) = is_lens s /\ is_work (hcrc2 s h) = is_work s /\ is_codes (hcrc2 s h) = is_codes s
  /\ is_window (hcrc2 s h) = is_window s /\ is_window_blk (hcrc2 s h) = is_window_blk s
  /\ is_wsize (hcrc2 s h) = is_wsize s /\ is_self_blk (hcrc2 s h) = is_self_blk s /\ is_wbits (hcrc2 s h) = is_wbits s.
Proof. intros s h. unfold hcrc2. destruct (hcrc_on s); repeat split; reflexivity. Qed.
Lemma hcrc4_facts : forall s h,
  is_mode (hcrc4 s h) = is_mode s /\ is_flags (hcrc4 s h) = is_flags s /\ is_wrap (hcrc4 s h) = is_wrap s
  /\ is_head (hcrc4 s h) = is_head s /\ is_length (hcrc4 s h) = is_length s
  /\ is_lens (hcrc4 s h) = is_lens s /\ is_work (hcrc4 s h) = is_work s /\ is_codes (hcrc4 s h) = is_codes s
  /\ is_window (hcrc4 s h) = is_window s /\ is_window_blk (hcrc4 s h) = is_window_blk s
  /\ is_wsize (hcrc4 s h) = is_wsize s /\ is_self_blk (hcrc4 s h) = is_self_blk s /\ is_wbits (hcrc4 s h) = is_wbits s.
Proof. intros s h. unfold hcrc4. destruct (hcrc_on s); repeat split; reflexivity. Qed.

Lemma crc_list_range : forall ck l, (forall b, In b l -> 0 <= b < 256) -> 0 <= icrc32_upd ck l < 2 ^ 64.
Proof.
  intros ck l Hl. unfold icrc32_upd. fold (crc32_upd ck l).
  pose proof (crc32_upd_range ck l Hl) as X. lia.
Qed.
Lemma wrap8_in2 : forall h b, In b [wrap8 h; wrap8 (Z.shiftr h 8)] -> 0 <= b < 256.
Proof. intros h b Hb. destruct Hb as [<-|[<-|[]]]; apply wrap8_range. Qed.
Lemma wrap8_in4 : forall h b, In b [wrap8 h; wrap8 (Z.shiftr h 8); wrap8 (Z.shiftr h 16); wrap8 (Z.shiftr h 24)] -> 0 <= b < 256.
Proof. intros h b Hb. destruct Hb as [<-|[<-|[<-|[<-|[]]]]]; apply wrap8_range. Qed.
Lemma hcrc2_iwf : forall s h, iwf s -> iwf (hcrc2 s h).
Proof. intros s h H. unfold hcrc2. destruct (hcrc_on s); [apply iwf_set_check; [apply crc_list_range; apply wrap8_in2 | exact H] | exact H]. Qed.
Lemma hcrc4_iwf : forall s h, iwf s -> iwf (hcrc4 s h).
Proof. intros s h H. unfold hcrc4. destruct (hcrc_on s); [apply iwf_set_check; [apply crc_list_range; apply wrap8_in4 | exact H] | exact H]. Qed.

Local Ltac inl_tac := cbn; repeat (first [left; reflexivity | right]).

(* [comment removed for export] *)
Lemma r00_facts : forall r1,
  ir_next (r00 r1) = ir_next r1 /\ ir_have (r00 r1) = ir_have r1 /\ ir_put (r00 r1) = ir_put r1 /\ ir_left (r00 r1) = ir_left r1
  /\ ir_hold (r00 r1) = 0 /\ ir_bits (r00 r1) = 0 /\ ir_in (r00 r1) = ir_in r1 /\ ir_out (r00 r1) = ir_out r1 /\ ir_ret (r00 r1) = ir_ret r1.
Proof. intros r1. unfold r00. destruct r1; repeat split; reflexivity. Qed.

Local Ltac inl6 H := cbn in H; destruct H as [<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].

Section ArmHDR.
  Variable arm_ok : Z -> iw -> bool.
  Hypothesis OK_TIME : forall flush w, is_mode (w_s w) = TIME -> arm_ok flush w = true -> leave_okb (w_s w) = true.
  Hypothesis OK_OS : forall flush w, is_mode (w_s w) = OS -> arm_ok flush w = true -> leave_okb (w_s w) = true.
  Hypothesis OK_EXLEN : forall flush w, is_mode (w_s w) = EXLEN -> arm_ok flush w = true -> leave_okb (w_s w) = true.
  (* [comment removed for export] *)
  Hypothesis OK_TIME_OS : forall flush s c r r', is_mode s = TIME -> arm_ok flush (mkW s c r) = true ->
    arm_ok flush (mkW (iset_mode s OS) c r') = true.
  Hypothesis OK_TIME_OSc : forall flush s c r ck r', is_mode s = TIME -> hcrc_on s = true -> arm_ok flush (mkW s c r) = true ->
    arm_ok flush (mkW (iset_mode (iset_check s ck) OS) c r') = true.
  Hypothesis OK_OS_EXLEN : forall flush s c r r', is_mode s = OS -> arm_ok flush (mkW s c r) = true ->
    arm_ok flush (mkW (iset_mode s EXLEN) c r') = true.
  Hypothesis OK_OS_EXLENc : forall flush s c r ck r', is_mode s = OS -> hcrc_on s = true -> arm_ok flush (mkW s c r) = true ->
    arm_ok flush (mkW (iset_mode (iset_check s ck) EXLEN) c r') = true.
  Hypothesis OK_OS_NAME : forall flush s c r r', is_mode s = OS -> Z.land (is_flags s) 1024 = 0 -> arm_ok flush (mkW s c r) = true ->
    arm_ok flush (mkW (iset_mode (iset_length s 0) NAME) c r') = true.
  Hypothesis OK_OS_NAMEc : forall flush s c r ck r', is_mode s = OS -> Z.land (is_flags s) 1024 = 0 -> hcrc_on s = true -> arm_ok flush (mkW s c r) = true ->
    arm_ok flush (mkW (iset_mode (iset_length (iset_check s ck) 0) NAME) c r') = true.
  Hypothesis OK_EXLEN_NAME : forall flush s c r r', is_mode s = EXLEN -> Z.land (is_flags s) 1024 = 0 -> arm_ok flush (mkW s c r) = true ->
    arm_ok flush (mkW (iset_mode (iset_length s 0) NAME) c r') = true.
  Hypothesis OK_EXLEN_EXTRA : forall flush s c r l r', is_mode s = EXLEN -> arm_ok flush (mkW s c r) = true ->
    arm_ok flush (mkW (iset_mode (iset_length s l) EXTRA) c r') = true.
  Hypothesis OK_EXLEN_EXTRAc : forall flush s c r ck l r', is_mode s = EXLEN -> hcrc_on s = true -> arm_ok flush (mkW s c r) = true ->
    arm_ok flush (mkW (iset_mode (iset_check (iset_length s l) ck) EXTRA) c r') = true.
End ArmHDR.
