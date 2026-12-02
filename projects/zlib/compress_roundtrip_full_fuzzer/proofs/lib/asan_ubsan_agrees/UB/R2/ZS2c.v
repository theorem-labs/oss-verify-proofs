(* U twin of           (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(** * R2.ZS2c — TYPE and TYPEDO at a call start (pc-inflate,           ; Z1's S2, piece 4)

    A call that starts at TYPE starts at TYPEDO instead (inflate_p's first line). With Z_NO_FLUSH, TYPE's arm is
    TYPEDO's arm, which reads [last], not the mode, and sets the mode on every path that runs. So a trip from a TYPE
    state and from the same state at TYPEDO end the same way when they run ([typedo_run]); a leave keeps the mode. *)

From Stdlib Require Import ZArith List Bool Lia Arith.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateFast.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateFastU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateArms.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZSem.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZMore.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZDisp.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHistV.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZRestart.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZRestart2.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope am_scope.

Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Definition mapS (s' : inflate_state) (r : ares unit) : ares unit :=
  match r with ARun x w => ARun x (wset_s w s') | ALeave w => ALeave (wset_s w s') | ARet rc w => ARet rc (wset_s w s') end.

Lemma pull_wset_s : forall w s', PULLBYTE (wset_s w s') = mapS s' (PULLBYTE w).
Proof. intros w s'. unfold PULLBYTE. cbn [w_r w_c wset_s]. destruct (ir_have (w_r w) =? 0); reflexivity. Qed.

Lemma nb_wset_s : forall k n w s', NEEDBITS_k k n (wset_s w s') = mapS s' (NEEDBITS_k k n w).
Proof.
  induction k as [|k IH]; intros n w s'; [reflexivity|].
  cbn [NEEDBITS_k]. rewrite !abind_run. cbn [gr w_r wset_s].
  destruct (ir_bits (w_r w) <? n); [| reflexivity].
  rewrite !abind_run, pull_wset_s. destruct (PULLBYTE w) as [[] w1 | w1 | rc w1]; cbn [mapS]; [apply IH | reflexivity | reflexivity].
Qed.

Lemma typedo_run : forall iv fl w w1, is_mode (w_s w) = TYPE -> arm_TYPEDO iv fl w = ARun tt w1 ->
  arm_TYPEDO iv fl (wset_s w (iset_mode (w_s w) TYPEDO)) = ARun tt w1.
Proof.
  intros iv fl w w1 Hm E. unfold arm_TYPEDO in *. rewrite gs_bind in *. cbv beta in *.
  change (is_last (w_s (wset_s w (iset_mode (w_s w) TYPEDO)))) with (is_last (w_s w)).
  destruct (negb (is_last (w_s w) =? 0)).
  - exact E.
  - rewrite abind_run in E |- *. unfold NEEDBITS in E |- *. rewrite nb_wset_s.
    destruct (NEEDBITS_k 8 3 w) as [[] w2 | w2 | rc w2] eqn:NB; cbn [mapS]; try discriminate E.
    destruct (needbits_frame 8 3 w tt w2 NB) as (S2 & _).
    replace (iset_mode (w_s w) TYPEDO) with (iset_mode (w_s w2) TYPEDO) by (rewrite S2; reflexivity).
    revert E. cbv [abind BITS gr us ur DROPBITS set_mode aret go_bad set_msg uc aleave].
    cbn [w_s w_c w_r wset_s wset_r wset_c].
    repeat match goal with |- context [if ?c then _ else _] => destruct c end;
      intros E; try discriminate E; injection E as <-; reflexivity.
Qed.

(** A dispatch at TYPE and at TYPEDO, from the same state otherwise. *)
Lemma typedo_dispatch : forall w w1, is_mode (w_s w) = TYPE -> dispatch ivar_slow Z_NO_FLUSH w = ARun tt w1 ->
  dispatch ivar_slow Z_NO_FLUSH (wset_s w (iset_mode (w_s w) TYPEDO)) = ARun tt w1.
Proof.
  intros w w1 Hm E. rewrite (dispatch_sel Z_NO_FLUSH w), Hm in E.
  rewrite (dispatch_sel Z_NO_FLUSH (wset_s w (iset_mode (w_s w) TYPEDO))).
  change (is_mode (w_s (wset_s w (iset_mode (w_s w) TYPEDO)))) with TYPEDO.
  change (sel Z_NO_FLUSH TYPE) with (arm_TYPE ivar_slow Z_NO_FLUSH) in E.
  change (sel Z_NO_FLUSH TYPEDO) with (arm_TYPEDO ivar_slow Z_NO_FLUSH).
  unfold arm_TYPE in E. change (iv_flush_exits ivar_slow && ((Z_NO_FLUSH =? Z_BLOCK) || (Z_NO_FLUSH =? Z_TREES)))
    with false in E. cbv iota in E.
  exact (typedo_run ivar_slow Z_NO_FLUSH w w1 Hm E).
Qed.

Lemma nb_leave_s : forall k n w w1, NEEDBITS_k k n w = ALeave w1 -> w_s w1 = w_s w.
Proof.
  induction k as [|k IH]; intros n w w1 E; [discriminate E|].
  rewrite nb_unfold in E. destruct (ir_bits (w_r w) <? n); [| discriminate E].
  destruct (PULLBYTE w) as [[] w2 | w2 | rc w2] eqn:P; [| | discriminate E].
  - rewrite (IH n w2 w1 E). unfold PULLBYTE in P. destruct (ir_have (w_r w) =? 0); [discriminate P|].
    injection P as <-. reflexivity.
  - injection E as <-. unfold PULLBYTE in P. destruct (ir_have (w_r w) =? 0); [| discriminate P].
    injection P as <-. reflexivity.
Qed.

(** A trip from TYPE that leaves keeps the mode; one never returns. *)
Lemma typedo_leave_mode : forall w w1, is_mode (w_s w) = TYPE ->
  dispatch ivar_slow Z_NO_FLUSH w = ALeave w1 -> is_mode (w_s w1) = TYPE.
Proof.
  intros w w1 Hm E. rewrite (dispatch_sel Z_NO_FLUSH w), Hm in E.
  change (sel Z_NO_FLUSH TYPE) with (arm_TYPE ivar_slow Z_NO_FLUSH) in E.
  unfold arm_TYPE in E. change (iv_flush_exits ivar_slow && ((Z_NO_FLUSH =? Z_BLOCK) || (Z_NO_FLUSH =? Z_TREES)))
    with false in E. cbv iota in E.
  unfold arm_TYPEDO in E. rewrite gs_bind in E. cbv beta in E.
  destruct (negb (is_last (w_s w) =? 0)).
  - exfalso. cbv [abind BYTEBITS ur set_mode us] in E. discriminate E.
  - rewrite abind_run in E. unfold NEEDBITS in E.
    destruct (NEEDBITS_k 8 3 w) as [[] w2 | w2 | rc w2] eqn:NB; try discriminate E.
    + exfalso. revert E. cbv [abind BITS gr us ur DROPBITS set_mode aret go_bad set_msg uc aleave].
      cbn [w_s w_c w_r wset_s wset_r wset_c ivar_slow iv_flush_exits andb].
      change (Z_NO_FLUSH =? Z_TREES) with false.
      repeat match goal with |- context [if ?c then _ else _] => destruct c end; intros E; discriminate E.
    + injection E as <-. rewrite (nb_leave_s 8 3 w w2 NB). exact Hm.
Qed.

Lemma nb_noret : forall k n w rc w1, NEEDBITS_k k n w <> ARet rc w1.
Proof.
  induction k as [|k IH]; intros n w rc w1 E; [discriminate E|].
  rewrite nb_unfold in E. destruct (ir_bits (w_r w) <? n); [| discriminate E].
  destruct (PULLBYTE w) as [[] w2 | w2 | rc2 w2] eqn:P; [exact (IH n w2 rc w1 E) | discriminate E |].
  unfold PULLBYTE in P. destruct (ir_have (w_r w) =? 0); discriminate P.
Qed.

Lemma typedo_noret : forall w rc w1, is_mode (w_s w) = TYPE -> dispatch ivar_slow Z_NO_FLUSH w <> ARet rc w1.
Proof.
  intros w rc w1 Hm E. rewrite (dispatch_sel Z_NO_FLUSH w), Hm in E.
  change (sel Z_NO_FLUSH TYPE) with (arm_TYPE ivar_slow Z_NO_FLUSH) in E.
  unfold arm_TYPE in E. change (iv_flush_exits ivar_slow && ((Z_NO_FLUSH =? Z_BLOCK) || (Z_NO_FLUSH =? Z_TREES)))
    with false in E. cbv iota in E.
  unfold arm_TYPEDO in E. rewrite gs_bind in E. cbv beta in E.
  destruct (negb (is_last (w_s w) =? 0)).
  - cbv [abind BYTEBITS ur set_mode us] in E. discriminate E.
  - rewrite abind_run in E. unfold NEEDBITS in E.
    destruct (NEEDBITS_k 8 3 w) as [[] w2 | w2 | rc2 w2] eqn:NB; try discriminate E.
    + revert E. cbv [abind BITS gr us ur DROPBITS set_mode aret go_bad set_msg uc aleave].
      cbn [w_s w_c w_r wset_s wset_r wset_c ivar_slow iv_flush_exits andb].
      repeat match goal with |- context [if ?c then _ else _] => destruct c end; intros E; discriminate E.
    + exact (nb_noret 8 3 w rc2 w2 NB).
Qed.

End RtBudS.
