(* U twin of             (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(** * R2.ZArmsH — CHECK (pc-inflate,           ; Z1's S2)

    CHECK reads [out - left] (this call's output count), folds it into the totals and the check, then sets
    [out := left].  Between those steps [out] is the same on both sides, so [More] holds again only at the end; the
    middle is one deterministic computation, done by hand. *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateFast.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateFastU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateArms.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZSem.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZMore.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZMono.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZArmsA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZArmsF.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZArmsG.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope am_scope.

Lemma arr_slice_nat_ext : forall {A} (a b : parr A) n p, (forall i, arr_get a i = arr_get b i) ->
  arr_slice_nat a p n = arr_slice_nat b p n.
Proof. intros A a b n. induction n as [|n IH]; intros p H; cbn [arr_slice_nat]; [reflexivity|]. rewrite H, IH by exact H. reflexivity. Qed.

Lemma arr_slice_ext : forall {A} (a b : parr A) p n, (forall i, arr_get a i = arr_get b i) ->
  arr_slice a p n = arr_slice b p n.
Proof. intros A a b p n H. unfold arr_slice. apply arr_slice_nat_ext, H. Qed.

(** The middle of CHECK, after NEEDBITS 32. *)
Definition check_mid : AM bool :=
  do r <- gr (fun r => r) ;
  let out := (ir_out r - ir_left r) in
  ur (fun r => irset_out r out) ;;
  uc (fun c => icset_total_out c (wrap64 (ic_total_out c + out))) ;;
  us (fun s => iset_total s (wrap64 (is_total s + out))) ;;
  do s <- gs (fun s => s) ;
  (if negb (Z.land (is_wrap s) 4 =? 0) && negb (out =? 0) then
     do bytes <- (fun w => ARun (arr_slice (ic_outbuf (w_c w)) (ir_put (w_r w) - out) out) w) ;
     set_adler_check (UPDATE_CHECK_bytes s (is_check s) bytes)
   else aret tt) ;;
  ur (fun r => irset_out r (ir_left r)) ;;
  do hold <- HOLD ;
  do s <- gs (fun s => s) ;
  let v := if negb (is_flags s =? 0) then hold else ZSWAP32 hold in
  if negb (Z.land (is_wrap s) 4 =? 0) && negb (v =? is_check s)
  then go_bad MSG_incorrect_data_check ;; aret false
  else INITBITS ;; aret true.

Lemma MonoA_check_mid : MonoA check_mid.
Proof.
  intros dI dO V u M. pose proof M as M'. more_open M'.
  assert (Eo : (ir_out (w_r u) - ir_left (w_r u)) = (ir_out (w_r V) - ir_left (w_r V)))
    by (rewrite Hou, Hlf; lia).
  unfold check_mid. cbv [abind gr ur uc us gs aret HOLD set_adler_check go_bad set_msg set_mode INITBITS].
  cbn [w_s w_c w_r wset_s wset_c wset_r ir_out ir_left ir_put ir_hold irset_out ic_total_out ic_outbuf
       icset_total_out].
  rewrite ?Eo, ?Hs, ?Hto, ?Hhd.
  set (o := (ir_out (w_r V) - ir_left (w_r V))).
  match goal with |- context [if ?b then _ else _] => destruct b end; cbv beta iota;
    cbn [w_s w_c w_r wset_s wset_c wset_r ir_out ir_left ir_put ir_hold irset_out ic_total_out ic_outbuf
         icset_total_out icset_adler];
    rewrite ?Hpt, ?Hhd, ?(arr_slice_ext (ic_outbuf (w_c u)) (ic_outbuf (w_c V))) by exact Hob;
    repeat (match goal with |- context [if ?b then _ else _] => destruct b end); cbv beta iota;
    ((split; [|split]);
     [ intros a V1 E; injection E as <- <-; eexists; split; [reflexivity|];
       constructor; cbn [w_s w_c w_r wset_s wset_c wset_r ir_next ir_have ir_put ir_left ir_hold ir_bits ir_in ir_out
                         ir_ret irset_out irset_hold irset_bits ic_input ic_outbuf ic_total_in ic_total_out ic_adler
                         ic_data_type ic_msg icset_total_out icset_adler icset_msg];
       first [ reflexivity | assumption | lia
             | (rewrite ?Hs, ?Hnx, ?Hhv, ?Hpt, ?Hlf, ?Hhd, ?Hbt, ?Hin, ?Hou, ?Hrt, ?Hti, ?Hto, ?Had, ?Hdt, ?Hms;
                first [reflexivity | lia]) ]
     | intros rc V1 E; discriminate E
     | intros V1 E; discriminate E ]).
Qed.

Lemma MonoA_CHECK : MonoA arm_CHECK.
Proof.
  unfold arm_CHECK. apply MonoA_bind; [apply MonoA_gs | intros s].
  apply MonoA_bind; [| intros ok].
  - apply MonoA_if; [| apply MonoA_ret]. apply MonoA_bind; [apply MonoA_NEEDBITS | intros _].
    exact MonoA_check_mid.
  - apply MonoA_if; [| apply MonoA_ret]. apply MonoA_bind; [apply MonoA_set_mode | intros _]. apply MonoA_LENGTH.
Qed.
