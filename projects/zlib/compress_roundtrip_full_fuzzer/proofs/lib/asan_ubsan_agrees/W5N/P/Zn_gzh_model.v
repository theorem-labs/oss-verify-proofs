(* W5N (                  , N6: gzip and auto-detect). NEW. The model's gzip header arms (FLAGS .. COMMENT), case by
   case:       's J6U model lemmas (E12,           ; stated over spec.zmodel) moved to W5's Z/ (Z/InflateArms is
   spec/zmodel/InflateArms up to comments) by                         Sources, in order:
   J6U/InflGzComM.v 01798f64e75a54511d8a60d5dcf4b348
   J6U/InflGzNameM.v 0a41e46e6c7e4525ef366e5e55af4881
   J6U/InflGzExtM.v 1a6307ebbd0b8f463150cf22e8927dd5
   J6U/InflGzExlM.v be118cdff1181b46f3e307bb902ccb30
   J6U/InflGzOsM.v dbdcd2f95324c444a2f0540aa6a93c99
   J6U/InflGzTmM.v 18e4f832a52f67d06a750784de5b50b7
   J6U/InflGzFlM.v 924e840d67c15dfdc19672199b7bac0f *)

From Stdlib Require Import ZArith.
From Stdlib Require Import NArith.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
From Stdlib Require Import Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import ZPropExecP.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import ZSeqExecP.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import SymEx2Expr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import ZChecksum.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import ZChkAdl.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import MemRel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import AdlerModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import RefInflateRel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import RefInflateCtx.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import RefInflateLoop.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import RefInflateArmLib.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.Z.RefInflateArmLib2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import ZProg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import InflateFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import InflateArms.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import Inflate.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

(** from J6U/InflGzComM.v *)
(** the state after the scan: check updated when the header crc is on; have -= copy, next += copy *)
Definition cm_s1 (s : inflate_state) (c : icall) (r : iregs) (copy : Z) : inflate_state :=
  if hcrc_on s then iset_check s (icrc32_upd (is_check s) (arr_slice (ic_input c) (ir_next r) copy)) else s.
Definition cm_r1 (r : iregs) (copy : Z) : iregs :=
  irset_next (irset_have r (wrap32 (ir_have r - copy))) (ir_next r + copy).

Lemma arm_COMMENT_skip_run : forall s c r, Z.land (is_flags s) 4096 = 0 ->
  arm_COMMENT (mkW s c r) = arm_HCRC (mkW (iset_mode s HCRC) c r).
Proof.
  intros s c r Hf. unfold arm_COMMENT, name_like. rewrite abind_run, abind_run, gs_eq. cbv beta iota.
  rewrite Hf. cbn [Z.eqb negb]. rewrite aret_eq. cbv beta iota. mstep1 set_mode_eq. reflexivity.
Qed.

Lemma arm_COMMENT_dry_run : forall s c r, Z.land (is_flags s) 4096 <> 0 -> ir_have r = 0 ->
  arm_COMMENT (mkW s c r) = ALeave (mkW s c r).
Proof.
  intros s c r Hf Hh. unfold arm_COMMENT, name_like. rewrite abind_run, abind_run, gs_eq. cbv beta iota.
  rewrite (proj2 (Z.eqb_neq _ _) Hf). cbn [negb].
  rewrite abind_run, gr_eq. cbv beta iota. rewrite Hh. cbn [Z.eqb]. rewrite aret_eq. cbv beta iota. reflexivity.
Qed.

Lemma arm_COMMENT_scan_run : forall s c r copy len, Z.land (is_flags s) 4096 <> 0 -> ir_have r <> 0 ->
  scan_zero (ic_input c) (ir_next r) (ir_have r) = (copy, len) ->
  arm_COMMENT (mkW s c r)
  = if negb (len =? 0) then ALeave (mkW (cm_s1 s c r copy) c (cm_r1 r copy))
    else arm_HCRC (mkW (iset_mode (cm_s1 s c r copy) HCRC) c (cm_r1 r copy)).
Proof.
  intros s c r copy len Hf Hh Hsz. unfold arm_COMMENT, name_like. rewrite abind_run, abind_run, gs_eq. cbv beta iota.
  rewrite (proj2 (Z.eqb_neq _ _) Hf). cbn [negb].
  rewrite abind_run, gr_eq. cbv beta iota. rewrite (proj2 (Z.eqb_neq _ _) Hh).
  rewrite abind_run. unfold aget at 1. cbv beta iota. change (w_c (mkW s c r)) with c.
  rewrite Hsz. cbv beta iota. unfold cm_s1, cm_r1.
  destruct (hcrc_on s).
  - rewrite abind_run. unfold crc_input at 1. cbv beta iota. unfold wset_s. cbn [w_s w_c w_r].
    mstep1 ur_eq. unfold wset_r. cbn [w_s w_c w_r].
    destruct (negb (len =? 0)); rewrite aret_eq; cbv beta iota; [reflexivity | mstep1 set_mode_eq; reflexivity].
  - rewrite abind_run, aret_eq. cbv beta iota. mstep1 ur_eq.
    destruct (negb (len =? 0)); rewrite aret_eq; cbv beta iota; [reflexivity | mstep1 set_mode_eq; reflexivity].
Qed.

(** from J6U/InflGzNameM.v *)
Lemma arm_NAME_skip_run : forall s c r, Z.land (is_flags s) 2048 = 0 ->
  arm_NAME (mkW s c r) = arm_COMMENT (mkW (iset_mode (iset_length s 0) COMMENT) c r).
Proof.
  intros s c r Hf. unfold arm_NAME, name_like. rewrite abind_run, abind_run, gs_eq. cbv beta iota.
  rewrite Hf. cbn [Z.eqb negb]. rewrite aret_eq. cbv beta iota. mstep1 us_eq. mstep1 set_mode_eq. reflexivity.
Qed.

Lemma arm_NAME_dry_run : forall s c r, Z.land (is_flags s) 2048 <> 0 -> ir_have r = 0 ->
  arm_NAME (mkW s c r) = ALeave (mkW s c r).
Proof.
  intros s c r Hf Hh. unfold arm_NAME, name_like. rewrite abind_run, abind_run, gs_eq. cbv beta iota.
  rewrite (proj2 (Z.eqb_neq _ _) Hf). cbn [negb].
  rewrite abind_run, gr_eq. cbv beta iota. rewrite Hh. cbn [Z.eqb]. rewrite aret_eq. cbv beta iota. reflexivity.
Qed.

Lemma arm_NAME_scan_run : forall s c r copy len, Z.land (is_flags s) 2048 <> 0 -> ir_have r <> 0 ->
  scan_zero (ic_input c) (ir_next r) (ir_have r) = (copy, len) ->
  arm_NAME (mkW s c r)
  = if negb (len =? 0) then ALeave (mkW (cm_s1 s c r copy) c (cm_r1 r copy))
    else arm_COMMENT (mkW (iset_mode (iset_length (cm_s1 s c r copy) 0) COMMENT) c (cm_r1 r copy)).
Proof.
  intros s c r copy len Hf Hh Hsz. unfold arm_NAME, name_like. rewrite abind_run, abind_run, gs_eq. cbv beta iota.
  rewrite (proj2 (Z.eqb_neq _ _) Hf). cbn [negb].
  rewrite abind_run, gr_eq. cbv beta iota. rewrite (proj2 (Z.eqb_neq _ _) Hh).
  rewrite abind_run. unfold aget at 1. cbv beta iota. change (w_c (mkW s c r)) with c.
  rewrite Hsz. cbv beta iota. unfold cm_s1, cm_r1.
  destruct (hcrc_on s).
  - rewrite abind_run. unfold crc_input at 1. cbv beta iota. unfold wset_s. cbn [w_s w_c w_r].
    mstep1 ur_eq. unfold wset_r. cbn [w_s w_c w_r].
    destruct (negb (len =? 0)); rewrite aret_eq; cbv beta iota; [reflexivity | mstep1 us_eq; mstep1 set_mode_eq; reflexivity].
  - rewrite abind_run, aret_eq. cbv beta iota. mstep1 ur_eq.
    destruct (negb (len =? 0)); rewrite aret_eq; cbv beta iota; [reflexivity | mstep1 us_eq; mstep1 set_mode_eq; reflexivity].
Qed.

(** from J6U/InflGzExtM.v *)
Definition ex_copy (s : inflate_state) (r : iregs) : Z := if ir_have r <? is_length s then ir_have r else is_length s.
(** the state after taking copy bytes: the header crc over them (cm_s1), length -= copy *)
Definition ex_s1 (s : inflate_state) (c : icall) (r : iregs) (copy : Z) : inflate_state :=
  iset_length (cm_s1 s c r copy) (wrap32 (is_length (cm_s1 s c r copy) - copy)).
Lemma ex_s1_length : forall s c r copy, is_length (ex_s1 s c r copy) = wrap32 (is_length s - copy).
Proof. intros s c r copy. unfold ex_s1, cm_s1. destruct (hcrc_on s); reflexivity. Qed.

Lemma arm_EXTRA_skip_run : forall s c r, Z.land (is_flags s) 1024 = 0 ->
  arm_EXTRA (mkW s c r) = arm_NAME (mkW (iset_mode (iset_length s 0) NAME) c r).
Proof.
  intros s c r Hf. unfold arm_EXTRA. rewrite abind_run, gs_eq. cbv beta iota.
  rewrite Hf. cbn [Z.eqb negb]. rewrite abind_run, aret_eq. cbv beta iota. mstep1 us_eq. mstep1 set_mode_eq. reflexivity.
Qed.

Lemma arm_EXTRA_zero_run : forall s c r, Z.land (is_flags s) 1024 <> 0 -> ex_copy s r = 0 ->
  arm_EXTRA (mkW s c r)
  = if negb (is_length s =? 0) then ALeave (mkW s c r) else arm_NAME (mkW (iset_mode (iset_length s 0) NAME) c r).
Proof.
  intros s c r Hf Hc. unfold arm_EXTRA. rewrite abind_run, gs_eq. cbv beta iota.
  rewrite (proj2 (Z.eqb_neq _ _) Hf). cbn [negb].
  rewrite abind_run, abind_run, gr_eq. cbv beta iota. unfold ex_copy in Hc. rewrite Hc. cbn [Z.eqb negb].
  rewrite abind_run, aret_eq. cbv beta iota. mstep1 (@gs_eq inflate_state).
  destruct (negb (is_length s =? 0)); rewrite aret_eq; cbv beta iota; [reflexivity | mstep1 us_eq; mstep1 set_mode_eq; reflexivity].
Qed.

Lemma arm_EXTRA_copy_run : forall s c r, Z.land (is_flags s) 1024 <> 0 -> ex_copy s r <> 0 ->
  arm_EXTRA (mkW s c r)
  = if negb (is_length (ex_s1 s c r (ex_copy s r)) =? 0) then ALeave (mkW (ex_s1 s c r (ex_copy s r)) c (cm_r1 r (ex_copy s r)))
    else arm_NAME (mkW (iset_mode (iset_length (ex_s1 s c r (ex_copy s r)) 0) NAME) c (cm_r1 r (ex_copy s r))).
Proof.
  intros s c r Hf Hc. unfold arm_EXTRA. rewrite abind_run, gs_eq. cbv beta iota.
  rewrite (proj2 (Z.eqb_neq _ _) Hf). cbn [negb].
  rewrite abind_run, abind_run, gr_eq. cbv beta iota. fold (ex_copy s r). rewrite (proj2 (Z.eqb_neq _ _) Hc). cbn [negb].
  unfold ex_s1, cm_s1, cm_r1.
  destruct (hcrc_on s).
  - rewrite abind_run, abind_run. unfold crc_input at 1. cbv beta iota. unfold wset_s. cbn [w_s w_c w_r].
    mstep1 ur_eq. unfold wset_r. cbn [w_s w_c w_r]. rewrite us_eq. cbv beta iota. mstep1 (@gs_eq inflate_state).
    match goal with |- context [if negb (?x =? 0) then aret false else aret true] => destruct (negb (x =? 0)) end;
      rewrite aret_eq; cbv beta iota; [reflexivity | mstep1 us_eq; mstep1 set_mode_eq; reflexivity].
  - rewrite abind_run, abind_run, aret_eq. cbv beta iota. mstep1 ur_eq. rewrite us_eq. cbv beta iota. mstep1 (@gs_eq inflate_state).
    match goal with |- context [if negb (?x =? 0) then aret false else aret true] => destruct (negb (x =? 0)) end;
      rewrite aret_eq; cbv beta iota; [reflexivity | mstep1 us_eq; mstep1 set_mode_eq; reflexivity].
Qed.

(** from J6U/InflGzExlM.v *)
(** the state after EXLEN's field: length := hold, then the header crc over its two bytes when it is on *)
Definition el_s1 (s : inflate_state) (hold : Z) : inflate_state :=
  if hcrc_on s
  then iset_check (iset_length s (wrap32 hold)) (icrc32_upd (is_check (iset_length s (wrap32 hold))) [wrap8 hold; wrap8 (Z.shiftr hold 8)])
  else iset_length s (wrap32 hold).

Lemma arm_EXLEN_skip_run : forall s c r, Z.land (is_flags s) 1024 = 0 ->
  arm_EXLEN (mkW s c r) = arm_EXTRA (mkW (iset_mode s EXTRA) c r).
Proof.
  intros s c r Hf. unfold arm_EXLEN. rewrite abind_run, gs_eq. cbv beta iota.
  rewrite Hf. cbn [Z.eqb negb]. rewrite abind_run, aret_eq. cbv beta iota. mstep1 set_mode_eq. reflexivity.
Qed.

Lemma arm_EXLEN_run : forall s c r r1, Z.land (is_flags s) 1024 <> 0 ->
  NEEDBITS 16 (mkW s c r) = ARun tt (mkW s c r1) ->
  arm_EXLEN (mkW s c r) = arm_EXTRA (mkW (iset_mode (el_s1 s (ir_hold r1)) EXTRA) c (irset_bits (irset_hold r1 0) 0)).
Proof.
  intros s c r r1 Hf HN. unfold arm_EXLEN. rewrite abind_run, gs_eq. cbv beta iota.
  rewrite (proj2 (Z.eqb_neq _ _) Hf). cbn [negb].
  rewrite abind_run, abind_run, HN. cbv beta iota. mstep1 HOLD_eq. mstep1 us_eq. unfold el_s1.
  destruct (hcrc_on s).
  - unfold CRC2. mstep1 us_eq. rewrite INITBITS_eq. cbv beta iota. mstep1 set_mode_eq. reflexivity.
  - mstep1 (@aret_eq unit). rewrite INITBITS_eq. cbv beta iota. mstep1 set_mode_eq. reflexivity.
Qed.

Lemma arm_EXLEN_leave : forall s c r w1, Z.land (is_flags s) 1024 <> 0 ->
  NEEDBITS 16 (mkW s c r) = ALeave w1 -> arm_EXLEN (mkW s c r) = ALeave w1.
Proof.
  intros s c r w1 Hf HN. unfold arm_EXLEN. rewrite abind_run, gs_eq. cbv beta iota.
  rewrite (proj2 (Z.eqb_neq _ _) Hf). cbn [negb].
  rewrite abind_run, abind_run, HN. reflexivity.
Qed.

(** from J6U/InflGzOsM.v *)
(** the state after OS's field: the header crc over hold's two bytes when it is on *)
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

(** from J6U/InflGzTmM.v *)
(** the state after TIME's field: the header crc over hold's four bytes when it is on *)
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

(** from J6U/InflGzFlM.v *)
(** flags := hold *)
Definition fl_s1 (s : inflate_state) (hold : Z) : inflate_state := iset_flags s (swrap32 hold).
(** then the header crc over hold's two bytes when it is on *)
Definition fl_s2 (s : inflate_state) (hold : Z) : inflate_state :=
  if hcrc_on (fl_s1 s hold)
  then iset_check (fl_s1 s hold) (icrc32_upd (is_check s) [wrap8 hold; wrap8 (Z.shiftr hold 8)])
  else fl_s1 s hold.

Lemma arm_FLAGS_bad1 : forall s c r r1,
  NEEDBITS 16 (mkW s c r) = ARun tt (mkW s c r1) -> Z.land (swrap32 (ir_hold r1)) 255 <> Z_DEFLATED ->
  arm_FLAGS (mkW s c r) = ARun tt (mkW (iset_mode (fl_s1 s (ir_hold r1)) BAD) (icset_msg c MSG_unknown_compression_method) r1).
Proof.
  intros s c r r1 HN Hm. unfold arm_FLAGS. rewrite abind_run, HN. cbv beta iota.
  mstep1 HOLD_eq. mstep1 us_eq. rewrite abind_run, gs_eq. cbv beta iota.
  change (is_flags (iset_flags s (swrap32 (ir_hold r1)))) with (swrap32 (ir_hold r1)).
  rewrite (proj2 (Z.eqb_neq _ _) Hm). cbn [negb]. rewrite go_bad_eq. reflexivity.
Qed.

Lemma arm_FLAGS_bad2 : forall s c r r1,
  NEEDBITS 16 (mkW s c r) = ARun tt (mkW s c r1) -> Z.land (swrap32 (ir_hold r1)) 255 = Z_DEFLATED ->
  Z.land (swrap32 (ir_hold r1)) 57344 <> 0 ->
  arm_FLAGS (mkW s c r) = ARun tt (mkW (iset_mode (fl_s1 s (ir_hold r1)) BAD) (icset_msg c MSG_unknown_header_flags_set) r1).
Proof.
  intros s c r r1 HN Hm Hf. unfold arm_FLAGS. rewrite abind_run, HN. cbv beta iota.
  mstep1 HOLD_eq. mstep1 us_eq. rewrite abind_run, gs_eq. cbv beta iota.
  change (is_flags (iset_flags s (swrap32 (ir_hold r1)))) with (swrap32 (ir_hold r1)).
  rewrite (proj2 (Z.eqb_eq _ _) Hm), (proj2 (Z.eqb_neq _ _) Hf). cbn [negb]. rewrite go_bad_eq. reflexivity.
Qed.

Lemma arm_FLAGS_run : forall s c r r1,
  NEEDBITS 16 (mkW s c r) = ARun tt (mkW s c r1) -> Z.land (swrap32 (ir_hold r1)) 255 = Z_DEFLATED ->
  Z.land (swrap32 (ir_hold r1)) 57344 = 0 ->
  arm_FLAGS (mkW s c r) = arm_TIME (mkW (iset_mode (fl_s2 s (ir_hold r1)) TIME) c (irset_bits (irset_hold r1 0) 0)).
Proof.
  intros s c r r1 HN Hm Hf. unfold arm_FLAGS. rewrite abind_run, HN. cbv beta iota.
  mstep1 HOLD_eq. mstep1 us_eq. rewrite abind_run, gs_eq. cbv beta iota.
  change (is_flags (iset_flags s (swrap32 (ir_hold r1)))) with (swrap32 (ir_hold r1)).
  rewrite (proj2 (Z.eqb_eq _ _) Hm), (proj2 (Z.eqb_eq _ _) Hf). cbn [negb].
  unfold fl_s2, fl_s1. destruct (hcrc_on (iset_flags s (swrap32 (ir_hold r1)))).
  - unfold CRC2. mstep1 us_eq. mstep1 INITBITS_eq. mstep1 set_mode_eq. reflexivity.
  - mstep1 (@aret_eq unit). mstep1 INITBITS_eq. mstep1 set_mode_eq. reflexivity.
Qed.

Lemma arm_FLAGS_leave : forall s c r w1,
  NEEDBITS 16 (mkW s c r) = ALeave w1 -> arm_FLAGS (mkW s c r) = ALeave w1.
Proof. intros s c r w1 HN. unfold arm_FLAGS. rewrite abind_run, HN. reflexivity. Qed.

(** [N6] HCRC (       , NEW: J6U has no model file for it): with FHCRC, NEEDBITS 16 and the header crc's low 16 bits
    against hold (wrap & 4); then check := crc32(0, Z_NULL, 0) (strm->adler too) and mode TYPE *)
Definition hc_ok (s : inflate_state) (c : icall) (r : iregs) : ares unit :=
  ARun tt (mkW (iset_mode (iset_check s icrc32_init) TYPE) (icset_adler c icrc32_init) r).

Lemma arm_HCRC_skip_run : forall s c r, Z.land (is_flags s) 512 = 0 -> arm_HCRC (mkW s c r) = hc_ok s c r.
Proof.
  intros s c r Hf. unfold arm_HCRC. rewrite abind_run, gs_eq. cbv beta iota.
  rewrite Hf. cbn [Z.eqb negb]. rewrite abind_run, aret_eq. cbv beta iota.
  mstep1 set_adler_check_eq. rewrite set_mode_eq. reflexivity.
Qed.

Lemma arm_HCRC_bad : forall s c r r1, Z.land (is_flags s) 512 <> 0 ->
  NEEDBITS 16 (mkW s c r) = ARun tt (mkW s c r1) ->
  Z.land (is_wrap s) 4 <> 0 -> ir_hold r1 <> Z.land (is_check s) 65535 ->
  arm_HCRC (mkW s c r) = ARun tt (mkW (iset_mode s BAD) (icset_msg c MSG_header_crc_mismatch) r1).
Proof.
  intros s c r r1 Hf HN Hw Hc. unfold arm_HCRC. rewrite abind_run, gs_eq. cbv beta iota.
  rewrite (proj2 (Z.eqb_neq _ _) Hf). cbn [negb].
  rewrite abind_run, abind_run, HN. cbv beta iota.
  mstep1 HOLD_eq. rewrite abind_run, gs_eq. cbv beta iota.
  rewrite (proj2 (Z.eqb_neq _ _) Hw), (proj2 (Z.eqb_neq _ _) Hc). cbn [negb andb].
  rewrite abind_run, go_bad_eq. cbv beta iota. rewrite aret_eq. cbv beta iota. rewrite aret_eq. reflexivity.
Qed.

Lemma arm_HCRC_ok_run : forall s c r r1, Z.land (is_flags s) 512 <> 0 ->
  NEEDBITS 16 (mkW s c r) = ARun tt (mkW s c r1) ->
  (Z.land (is_wrap s) 4 = 0 \/ ir_hold r1 = Z.land (is_check s) 65535) ->
  arm_HCRC (mkW s c r) = hc_ok s c (irset_bits (irset_hold r1 0) 0).
Proof.
  intros s c r r1 Hf HN Hok. unfold arm_HCRC. rewrite abind_run, gs_eq. cbv beta iota.
  rewrite (proj2 (Z.eqb_neq _ _) Hf). cbn [negb].
  rewrite abind_run, abind_run, HN. cbv beta iota.
  mstep1 HOLD_eq. rewrite abind_run, gs_eq. cbv beta iota.
  replace (negb (Z.land (is_wrap s) 4 =? 0) && negb (ir_hold r1 =? Z.land (is_check s) 65535)) with false
    by (destruct Hok as [E|E]; rewrite E; [reflexivity| rewrite Z.eqb_refl, Bool.andb_false_r; reflexivity]).
  mstep1 INITBITS_eq. rewrite aret_eq. cbv beta iota.
  mstep1 set_adler_check_eq. rewrite set_mode_eq. reflexivity.
Qed.

Lemma arm_HCRC_leave : forall s c r w1, Z.land (is_flags s) 512 <> 0 ->
  NEEDBITS 16 (mkW s c r) = ALeave w1 -> arm_HCRC (mkW s c r) = ALeave w1.
Proof.
  intros s c r w1 Hf HN. unfold arm_HCRC. rewrite abind_run, gs_eq. cbv beta iota.
  rewrite (proj2 (Z.eqb_neq _ _) Hf). cbn [negb].
  rewrite abind_run, abind_run, HN. reflexivity.
Qed.
