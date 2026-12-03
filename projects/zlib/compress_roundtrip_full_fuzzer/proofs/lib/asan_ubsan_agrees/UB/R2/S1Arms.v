(* U twin of             (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(** * R2.S1Arms — the slow arms LEN .. MATCH read as SDEC and named continuations (            ,           ; S1)

    Equations only: [dispatch] at the modes S1 visits, arm_LEN / arm_DIST as [SDEC] with their continuations, and
    the continuations LENEXT / DISTEXT as named pieces. *)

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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.S1Fast.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.S1Bits.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.S1Fwd.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.S1Slow.
Local Open Scope Z_scope.

Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Lemma dispatch_LEN : forall fl w, is_mode (w_s w) = LEN -> dispatch ivar_slow fl w = arm_LEN ivar_slow w.
Proof. intros fl w H. unfold dispatch, abind, gs. cbv beta iota zeta. rewrite H. reflexivity. Qed.

Lemma dispatch_LIT : forall fl w, is_mode (w_s w) = LIT -> dispatch ivar_slow fl w = arm_LIT w.
Proof. intros fl w H. unfold dispatch, abind, gs. cbv beta iota zeta. rewrite H. reflexivity. Qed.

Lemma dispatch_MATCH : forall fl w, is_mode (w_s w) = MATCH -> dispatch ivar_slow fl w = arm_MATCH ivar_slow w.
Proof. intros fl w H. unfold dispatch, abind, gs. cbv beta iota zeta. rewrite H. reflexivity. Qed.

Definition TL (here : Z) : bool := negb (code_op here =? 0) && (Z.land (code_op here) 240 =? 0).
Definition TD (here : Z) : bool := Z.land (code_op here) 240 =? 0.

Definition LENK (here : Z) : AM unit :=
  abind (us (fun s => iset_length s (code_val here))) (fun _ =>
  if code_op here =? 0 then set_mode LIT
  else if negb (Z.land (code_op here) 32 =? 0) then abind (set_back ivar_slow (-1)) (fun _ => set_mode TYPE)
  else if negb (Z.land (code_op here) 64 =? 0) then go_bad MSG_invalid_literal_length_code
  else abind (us (fun s => iset_extra s (Z.land (code_op here) 15))) (fun _ =>
       abind (set_mode LENEXT) (fun _ => arm_LENEXT ivar_slow))).

Definition DISTK (here : Z) : AM unit :=
  if negb (Z.land (code_op here) 64 =? 0) then go_bad MSG_invalid_distance_code
  else abind (us (fun s => iset_extra (iset_offset s (code_val here)) (Z.land (code_op here) 15))) (fun _ =>
       abind (set_mode DISTEXT) (fun _ => arm_DISTEXT ivar_slow)).

Lemma arm_LEN_slow : forall w,
  arm_LEN ivar_slow w = SDEC (is_lencode (w_s w)) (is_lenbits (w_s w)) TL LENK (wset_s w (iset_back (w_s w) 0)).
Proof. intros w. reflexivity. Qed.

Lemma arm_DIST_slow : forall w, arm_DIST ivar_slow w = SDEC (is_distcode (w_s w)) (is_distbits (w_s w)) TD DISTK w.
Proof. intros w. reflexivity. Qed.

(** The extra-bits pieces of LENEXT and DISTEXT. *)
Definition XB (set : inflate_state -> Z -> inflate_state) (n : Z) : AM unit :=
  abind (NEEDBITS n) (fun _ => abind (BITS n) (fun v => abind (us (fun s => set s v)) (fun _ =>
  abind (DROPBITS n) (fun _ => add_back ivar_slow n)))).

Lemma arm_LENEXT_slow : forall w,
  arm_LENEXT ivar_slow w
  = abind (if negb (is_extra (w_s w) =? 0)
           then XB (fun s v => iset_length s (wrap32 (is_length s + v))) (is_extra (w_s w)) else aret tt) (fun _ =>
    abind (us (fun s => iset_was s (is_length s))) (fun _ =>
    abind (set_mode DIST) (fun _ => arm_DIST ivar_slow))) w.
Proof. intros w. reflexivity. Qed.

Lemma arm_DISTEXT_slow : forall w,
  arm_DISTEXT ivar_slow w
  = abind (if negb (is_extra (w_s w) =? 0)
           then XB (fun s v => iset_offset s (wrap32 (is_offset s + v))) (is_extra (w_s w)) else aret tt) (fun _ =>
    abind (set_mode MATCH) (fun _ => arm_MATCH ivar_slow)) w.
Proof. intros w. reflexivity. Qed.

End RtBudS.
