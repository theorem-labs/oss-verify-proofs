(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* U twin of           (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(** * R2.ZRet — a trip of the slow machine returns only Z_NEED_DICT, Z_MEM_ERROR or Z_STREAM_ERROR (pc-inflate,
                ; Z1's S2, the fact T_RETRET of ZS2n)

    [RETOK m]: every return of [m] carries one of the three codes. It composes through binds, so the tactic [rt]
    walks a program without intermediate relations: binds, branches, the three exits, the primitives (which never
    return), and the proved arms through the [rtcalls] hints. *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.InflateFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.ZlibSpec.zmodel.InflateFastU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.InflateArms.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.ZlibSpec.zmodel.InflateArmsU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.R2.ZSem.
Local Open Scope Z_scope.

Definition RCODE (rc : Z) : Prop := rc = Z_NEED_DICT \/ rc = Z_MEM_ERROR \/ rc = Z_STREAM_ERROR.

Definition RETOK {A} (m : AM A) : Prop := forall w rc w', m w = ARet rc w' -> RCODE rc.

Lemma RETOK_bind : forall {A B} (m : AM A) (f : A -> AM B), RETOK m -> (forall x, RETOK (f x)) -> RETOK (abind m f).
Proof.
  intros A B m f Hm Hf w rc w' E. rewrite abind_run in E.
  destruct (m w) as [x w1 | w1 | rc1 w1] eqn:Em; [exact (Hf x w1 rc w' E) | discriminate E|].
  injection E as <- <-. exact (Hm w rc1 w1 Em).
Qed.

Lemma RETOK_ret : forall {A} (a : A), RETOK (aret a).
Proof. intros A a w rc w' E. discriminate E. Qed.
Lemma RETOK_leave : forall {A}, RETOK (@aleave A).
Proof. intros A w rc w' E. discriminate E. Qed.
Lemma RETOK_return : forall {A} rc0, RCODE rc0 -> RETOK (@areturn A rc0).
Proof. intros A rc0 H w rc w' E. injection E as <- <-. exact H. Qed.

(** A program that always runs never returns. *)
Lemma RETOK_run : forall {A} (m : AM A), (forall w, exists x w', m w = ARun x w') -> RETOK m.
Proof. intros A m H w rc w' E. destruct (H w) as (x & w1 & E1). rewrite E1 in E. discriminate E. Qed.

Lemma RETOK_PULLBYTE : RETOK PULLBYTE.
Proof. intros w rc w' E. unfold PULLBYTE in E. cbv beta zeta in E. destruct (_ =? 0); discriminate E. Qed.

Ltac rt_step :=
  lazymatch goal with
  | |- RETOK (abind _ _) => apply RETOK_bind; [| intros ?x; cbv beta iota zeta]
  | |- RETOK (match ?t with _ => _ end) => destruct t; cbv beta iota zeta
  | |- RETOK (aret _) => apply RETOK_ret
  | |- RETOK aleave => apply RETOK_leave
  | |- RETOK (areturn _) => apply RETOK_return; unfold RCODE;
                            first [left; reflexivity | right; left; reflexivity | right; right; reflexivity]
  | |- RETOK PULLBYTE => apply RETOK_PULLBYTE
  | |- RETOK (gs _) => apply RETOK_run; intros ?w; eexists; eexists; reflexivity
  | |- RETOK (gr _) => apply RETOK_run; intros ?w; eexists; eexists; reflexivity
  | |- RETOK (us _) => apply RETOK_run; intros ?w; eexists; eexists; reflexivity
  | |- RETOK (uc _) => apply RETOK_run; intros ?w; eexists; eexists; reflexivity
  | |- RETOK (ur _) => apply RETOK_run; intros ?w; eexists; eexists; reflexivity
  | |- RETOK (amodify _) => apply RETOK_run; intros ?w; eexists; eexists; reflexivity
  | |- RETOK aget => apply RETOK_run; intros ?w; eexists; eexists; reflexivity
  | |- RETOK (fun w => _) =>
      let w := fresh "w" in let rc := fresh "rc" in let w' := fresh "w'" in let E := fresh "E" in
      intros w rc w' E; cbv beta in E;
      repeat match type of E with context [match ?t with _ => _ end] => destruct t end; discriminate E
  | |- _ => first [ assumption | solve [eauto with rtcalls] ]
  end.
Ltac rt := repeat rt_step.

Create HintDb rtcalls discriminated.

Ltac rt_unf :=
  cbv beta iota zeta delta [set_lens lens_repeat set_adler_check CRC2 CRC4 BITS HOLD DROPBITS INITBITS BYTEBITS
                             aux set_back add_back set_mode set_msg go_bad crc_input NEEDBITS DECODE1 DECODE2].

Lemma RETOK_NEEDBITS_k : forall k n, RETOK (NEEDBITS_k k n).
Proof. induction k as [|k IH]; intros n; cbn [NEEDBITS_k]; rt. Qed.
Lemma RETOK_DECODE_k : forall k p index need, RETOK (DECODE_k k p index need).
Proof. induction k as [|k IH]; intros p index need; cbn [DECODE_k]; unfold HOLD; rt. Qed.
Global Hint Resolve RETOK_NEEDBITS_k RETOK_DECODE_k : rtcalls.

Ltac rt_arm := rt_unf; rt.

Lemma R_DONE : RETOK arm_DONE. Proof. unfold arm_DONE. rt_arm. Qed.
Global Hint Resolve R_DONE : rtcalls.
Lemma R_LENGTH : RETOK arm_LENGTH. Proof. unfold arm_LENGTH. rt_arm. Qed.
Global Hint Resolve R_LENGTH : rtcalls.
Lemma R_CHECK : RETOK arm_CHECK. Proof. unfold arm_CHECK. rt_arm. Qed.
Lemma R_LIT : RETOK arm_LIT. Proof. unfold arm_LIT. rt_arm. Qed.
Lemma R_MATCH : forall iv, RETOK (arm_MATCH iv). Proof. intros iv. unfold arm_MATCH. rt_arm. Qed.
Global Hint Resolve R_CHECK R_LIT R_MATCH : rtcalls.
Lemma R_DISTEXT : forall iv, RETOK (arm_DISTEXT iv). Proof. intros iv. unfold arm_DISTEXT. rt_arm. Qed.
Global Hint Resolve R_DISTEXT : rtcalls.
Lemma R_DIST : forall iv, RETOK (arm_DIST iv). Proof. intros iv. unfold arm_DIST. rt_arm. Qed.
Global Hint Resolve R_DIST : rtcalls.
Lemma R_LENEXT : forall iv, RETOK (arm_LENEXT iv). Proof. intros iv. unfold arm_LENEXT. rt_arm. Qed.
Global Hint Resolve R_LENEXT : rtcalls.
Lemma R_LEN : forall iv, RETOK (arm_LEN iv). Proof. intros iv. unfold arm_LEN. rt_arm. Qed.
Global Hint Resolve R_LEN : rtcalls.
Lemma R_LEN_ : forall iv, RETOK (arm_LEN_ iv). Proof. intros iv. unfold arm_LEN_. rt_arm. Qed.
Global Hint Resolve R_LEN_ : rtcalls.
Lemma R_COPY : RETOK arm_COPY. Proof. unfold arm_COPY. rt_arm. Qed.
Global Hint Resolve R_COPY : rtcalls.
Lemma R_COPY_ : RETOK arm_COPY_. Proof. unfold arm_COPY_. rt_arm. Qed.
Global Hint Resolve R_COPY_ : rtcalls.
Lemma R_STORED : forall iv fl, RETOK (arm_STORED iv fl). Proof. intros iv fl. unfold arm_STORED. rt_arm. Qed.
Lemma R_clbody : RETOK codelens_body. Proof. unfold codelens_body. rt_arm. Qed.
Global Hint Resolve R_clbody : rtcalls.
Lemma R_clwhile : forall k, RETOK (codelens_while k).
Proof. induction k as [|k IH]; cbn [codelens_while]; rt. Qed.
Global Hint Resolve R_clwhile : rtcalls.
Lemma R_CODELENS : forall iv fl, RETOK (arm_CODELENS iv fl). Proof. intros iv fl. unfold arm_CODELENS. rt_arm. Qed.
Global Hint Resolve R_CODELENS : rtcalls.
Lemma R_llw1 : forall k, RETOK (lenlens_while1 k).
Proof. induction k as [|k IH]; cbn [lenlens_while1]; rt_arm. Qed.
Lemma R_llw2 : forall k, RETOK (lenlens_while2 k).
Proof. induction k as [|k IH]; cbn [lenlens_while2]; rt_arm. Qed.
Global Hint Resolve R_llw1 R_llw2 : rtcalls.
Lemma R_LENLENS : forall iv fl, RETOK (arm_LENLENS iv fl). Proof. intros iv fl. unfold arm_LENLENS. rt_arm. Qed.
Global Hint Resolve R_LENLENS : rtcalls.
Lemma R_TABLE : forall iv fl, RETOK (arm_TABLE iv fl). Proof. intros iv fl. unfold arm_TABLE. rt_arm. Qed.
Lemma R_TYPEDO : forall iv fl, RETOK (arm_TYPEDO iv fl). Proof. intros iv fl. unfold arm_TYPEDO. rt_arm. Qed.
Global Hint Resolve R_TYPEDO : rtcalls.
Lemma R_TYPE : forall iv fl, RETOK (arm_TYPE iv fl). Proof. intros iv fl. unfold arm_TYPE. rt_arm. Qed.
Global Hint Resolve R_TYPE : rtcalls.
Lemma R_BAD : RETOK arm_BAD. Proof. unfold arm_BAD. rt_arm. Qed.
Lemma R_MEM : RETOK arm_MEM. Proof. unfold arm_MEM. rt_arm. Qed.
Lemma R_SYNC : RETOK arm_SYNC. Proof. unfold arm_SYNC. rt_arm. Qed.
Lemma R_HCRC : RETOK arm_HCRC. Proof. unfold arm_HCRC. rt_arm. Qed.
Global Hint Resolve R_HCRC : rtcalls.
Lemma R_name_like : forall flag, RETOK (name_like flag). Proof. intros flag. unfold name_like. rt_arm. Qed.
Global Hint Resolve R_name_like : rtcalls.
Lemma R_COMMENT : RETOK arm_COMMENT. Proof. unfold arm_COMMENT. rt_arm. Qed.
Global Hint Resolve R_COMMENT : rtcalls.
Lemma R_NAME : RETOK arm_NAME. Proof. unfold arm_NAME. rt_arm. Qed.
Global Hint Resolve R_NAME : rtcalls.
Lemma R_EXTRA : RETOK arm_EXTRA. Proof. unfold arm_EXTRA. rt_arm. Qed.
Global Hint Resolve R_EXTRA : rtcalls.
Lemma R_EXLEN : RETOK arm_EXLEN. Proof. unfold arm_EXLEN. rt_arm. Qed.
Global Hint Resolve R_EXLEN : rtcalls.
Lemma R_OS : RETOK arm_OS. Proof. unfold arm_OS. rt_arm. Qed.
Global Hint Resolve R_OS : rtcalls.
Lemma R_TIME : RETOK arm_TIME. Proof. unfold arm_TIME. rt_arm. Qed.
Global Hint Resolve R_TIME : rtcalls.
Lemma R_FLAGS : RETOK arm_FLAGS. Proof. unfold arm_FLAGS. rt_arm. Qed.
Lemma R_HEAD : forall iv, RETOK (arm_HEAD iv). Proof. intros iv. unfold arm_HEAD. rt_arm. Qed.
Lemma R_DICT : forall iv fl, RETOK (arm_DICT iv fl). Proof. intros iv fl. unfold arm_DICT. rt_arm. Qed.
Global Hint Resolve R_DICT : rtcalls.
Lemma R_DICTID : forall iv fl, RETOK (arm_DICTID iv fl). Proof. intros iv fl. unfold arm_DICTID. rt_arm. Qed.
Global Hint Resolve R_STORED R_TABLE R_BAD R_MEM R_SYNC R_FLAGS R_HEAD R_DICTID : rtcalls.

(** The hints for the arms fit by name only: without this, [eauto] unfolds the arms to compare them. *)
#[local] Hint Constants Opaque : rtcalls.

(** T_RETRET *)
Theorem RETRET_dispatch : forall iv fl w rc w1, dispatch iv fl w = ARet rc w1 ->
  rc = Z_NEED_DICT \/ rc = Z_MEM_ERROR \/ rc = Z_STREAM_ERROR.
Proof.
  intros iv fl. assert (H : RETOK (dispatch iv fl)) by (unfold dispatch; rt).
  intros w rc w1 E. exact (H w rc w1 E).
Qed.
