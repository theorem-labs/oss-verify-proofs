(* W5W (                  , the UBSan bridge): W5N/P/Zn_gz_pure.v md5                                 , image-free, renamed to the U trees (                ). *)
(* W5N (                  , N6: gzip and auto-detect). NEW. The model's LENGTH arm at a gzip stream (wrap and flags
   both set): NEEDBITS 32, then the trailer's length check against the low 32 bits of the total (wrap & 4), then DONE.
   W5P Z/RefInflateA_LENGTH.arm_LENGTH_skip is the zlib case (flags 0). *)

From Stdlib Require Import ZArith.
From Stdlib Require Import NArith.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
From Stdlib Require Import Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z Require Import ZPropExecP.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z Require Import ZSeqExecP.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z Require Import SymEx2Expr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z Require Import ZChecksum.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z Require Import ZChkAdl.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z Require Import MemRel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z Require Import AdlerModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z Require Import RefInflateRel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z Require Import RefInflateCtx.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z Require Import RefInflateLoop.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z Require Import RefInflateArmLib.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5P.Z.RefInflateArmLib2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5P.Z.RefInflateA_HDR.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5P.Z.RefInflateA_LENGTH.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z Require Import ZProg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z Require Import InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z Require Import InflateFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z Require Import InflateArms.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z Require Import Inflate.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

(** after NEEDBITS 32: the length check (wrap & 4) against total's low 32 bits; BAD, or INITBITS and DONE *)
Definition lgz_res (s : inflate_state) (c : icall) (r1 : iregs) : ares unit :=
  if negb (Z.land (is_wrap s) 4 =? 0) && negb (ir_hold r1 =? Z.land (is_total s) 4294967295)
  then ARun tt (mkW (iset_mode s BAD) (icset_msg c MSG_incorrect_length_check) r1)
  else ALeave (done_w s c (r00 r1)).

Lemma arm_LENGTH_gz : forall s c r, is_wrap s <> 0 -> is_flags s <> 0 ->
  arm_LENGTH (mkW s c r) =
    match NEEDBITS 32 (mkW s c r) with
    | ARun _ (mkW s1 c1 r1) => lgz_res s1 c1 r1
    | ALeave w1 => ALeave w1
    | ARet rc w1 => ARet rc w1
    end.
Proof.
  intros s c r Hw Hf. unfold arm_LENGTH. mstep1 (@gs_eq inflate_state).
  replace (negb (is_wrap s =? 0) && negb (is_flags s =? 0)) with true
    by (rewrite (proj2 (Z.eqb_neq _ _) Hw), (proj2 (Z.eqb_neq _ _) Hf); reflexivity).
  rewrite abind_run. rewrite abind_run.
  destruct (NEEDBITS 32 (mkW s c r)) as [[] [s1 c1 r1] | w1 | rc w1] eqn:HN; try reflexivity.
  destruct (NEEDBITS_k_run 8 32 s c r s1 c1 r1 HN) as [-> ->].
  cbv beta iota.
  mstep1 HOLD_eq. mstep1 (@gs_eq inflate_state). unfold lgz_res.
  destruct (negb (Z.land (is_wrap s) 4 =? 0) && negb (ir_hold r1 =? Z.land (is_total s) 4294967295)).
  - rewrite abind_run. rewrite go_bad_eq. cbv beta iota. rewrite aret_eq. reflexivity.
  - rewrite abind_run. rewrite INITBITS_eq. cbv beta iota. rewrite aret_eq. cbv beta iota.
    mstep1 set_mode_eq. unfold arm_DONE. mstep1 ur_eq. rewrite aleave_eq. reflexivity.
Qed.
