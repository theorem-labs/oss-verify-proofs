(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs. *)
(* Modified by Theorem Labs, 2026-11: its module paths are now those of lib/asan_agrees_alloc_forced_only/. *)
From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import Bool.
From Stdlib Require Import Lia.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZProg.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import InflateState.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import Inftrees.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import InflateFast.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import InflateArms.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import Inflate.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import InftreesCoverage.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ModelRel.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import AdlerModel.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import SymEx2Expr.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import RefZApi.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import RefInflateRel.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import RefUpdWin1.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import RefInflate_runA.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import RefInflateCalleeSpec2.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import RefInflateSafeD.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import RefInflateSafeT.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import RefInflateSafeH.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import RefInflateSafeK.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import RefInflateSafeS1.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import RefInflateSafeS2.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import RefInflateSafeS3.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import RefInflateSafeFR.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import RefInflateSafeTY.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import RefInflateEqD.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import RefInflateEqF.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import RefInflateEqS.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import RefInflateA_LENLENS1.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

Lemma ZSWAP32_range : forall q, 0 <= ZSWAP32 q < 2 ^ 32.
Proof.
  intros q. unfold ZSWAP32.
  pose proof (land_upper 255 (Z.shiftr q 24) ltac:(lia)) as A. rewrite Z.land_comm in A.
  pose proof (land_upper 65280 (Z.shiftr q 8) ltac:(lia)) as B. rewrite Z.land_comm in B.
  pose proof (land_upper 65280 q ltac:(lia)) as C. rewrite Z.land_comm in C.
  pose proof (land_upper 255 q ltac:(lia)) as D. rewrite Z.land_comm in D.
  rewrite !Z.shiftl_mul_pow2 by lia. change (2 ^ 8) with 256. change (2 ^ 24) with 16777216.
  rewrite wrap64_small by (unfold two64; lia). lia.
Qed.

Section FrameD.
  Variable HD : Z.

  Definition FD (w : iw) : Prop := is_havedict (w_s w) = HD /\ is_mode (w_s w) <> DICT /\ ir_ret (w_r w) <> Z_NEED_DICT.
  Definition FDr {A} (res : ares A) : Prop :=
    match res with ARun _ w => FD w | ALeave w => FD w | ARet rc w => FD w /\ rc <> Z_NEED_DICT end.

  Section Rules.
    Context {A B : Type}.
    Lemma FDr_bind : forall (m : AM A) (f : A -> AM B) w,
      FDr (m w) -> (forall a w', FD w' -> FDr (f a w')) -> FDr (abind m f w).
    Proof. intros m f w Hm Hf. unfold abind. destruct (m w) as [a w'|w'|rc w']; [exact (Hf a w' Hm) | exact Hm | exact Hm]. Qed.
    Lemma FDr_bind_run : forall (m : AM A) (f : A -> AM B) w a w',
      m w = ARun a w' -> FDr (f a w') -> FDr (abind m f w).
    Proof. intros m f w a w' E H. unfold abind. rewrite E. exact H. Qed.
  End Rules.

  Lemma restore_fd : forall w, FD w -> FDr (amodify RESTORE w).
  Proof. intros [s c r] (F1 & F2 & F3). unfold FDr, amodify, RESTORE, FD. cbn [w_s w_c w_r] in *. sacc. exact (conj F1 (conj F2 F3)). Qed.

  Lemma fast_fd : forall w, is_mode (w_s w) = LEN -> FD w -> FDr (amodify (fun w0 => LOAD (inflate_fast (RESTORE w0))) w).
  Proof.
    intros [s c r] E (F1 & F2 & F3). cbn [w_s w_c w_r] in *. unfold FDr, amodify, RESTORE. cbn [w_s w_c w_r].
    match goal with |- context [inflate_fast (mkW ?a ?b ?d)] =>
      rewrite (inflate_fast_eqo a b d); pose proof (ff_loopo_mode a b d) as HM; destruct (ff_loopo a b d) as [f mm] end.
    cbn [snd] in HM. unfold ff_posto, LOAD. cbv zeta.
    destruct mm as [[md [mg|]]|]; cbn [w_s w_c w_r]; unfold wset_r, FD; cbn [w_s w_c w_r]; sacc.
    - destruct HM as [-> | ->]; (split; [exact F1 | split; [intros XX; cbv in XX; discriminate XX | exact F3]]).
    - destruct HM as [-> | ->]; (split; [exact F1 | split; [intros XX; cbv in XX; discriminate XX | exact F3]]).
    - exact (conj F1 (conj F2 F3)).
  Qed.

  Ltac fd_state :=
    first [ assumption
          | unfold FD; cbn [w_s w_c w_r wset_s wset_c wset_r RESTORE]; unfold fixedtables; sacc; rewrite ?arr_len_set, ?arr_len_blit;
            repeat match goal with |- _ /\ _ => split end;
            first [ assumption | reflexivity | (intros XX; cbv in XX; discriminate XX)
                  | match goal with H : is_mode ?s = _ |- is_mode ?s <> _ => rewrite H; intros XX; cbv in XX; discriminate XX end
                  | match goal with |- (if ?b then _ else _) <> _ => destruct b; intros XX; cbv in XX; discriminate XX end
                  | (unfold Z_OK, Z_STREAM_END, Z_DATA_ERROR, Z_MEM_ERROR, Z_NEED_DICT, Z_BUF_ERROR, Z_STREAM_ERROR; lia)
                  | match goal with IT : inflate_table _ _ _ _ _ _ _ _ = (?ret, _, _, _, _) |- _ =>
                      destruct (inflate_table_ret _ _ _ _ _ _ _ _ _ _ _ _ _ IT) as [E0 | [E0 | E0]]; rewrite E0; intros XX; cbv in XX; discriminate XX end
                  | lia ] ].

  Create HintDb fd discriminated.

  Ltac fd_step :=
    cbv beta zeta;
    lazymatch goal with
    | |- forall a w, FD w -> _ => intros ? ? (?&?&?)
    | |- FDr (ARun _ _) => unfold FDr; fd_state
    | |- FDr (ALeave _) => unfold FDr; fd_state
    | |- FDr (ARet _ _) => unfold FDr; split; [fd_state | intros XX; cbv in XX; discriminate XX]
    | |- FDr (abind (gs _) _ _) => eapply FDr_bind_run; [reflexivity|]
    | |- FDr (abind (gr _) _ _) => eapply FDr_bind_run; [reflexivity|]
    | |- FDr (abind (gc _) _ _) => eapply FDr_bind_run; [reflexivity|]
    | |- FDr (abind aget _ _) => eapply FDr_bind_run; [reflexivity|]
    | |- FDr (abind (BITS _) _ _) => eapply FDr_bind_run; [reflexivity|]
    | |- FDr (abind HOLD _ _) => eapply FDr_bind_run; [reflexivity|]
    | |- FDr (abind (us _) _ _) => eapply FDr_bind_run; [reflexivity|]
    | |- FDr (abind (uc _) _ _) => eapply FDr_bind_run; [reflexivity|]
    | |- FDr (abind (ur _) _ _) => eapply FDr_bind_run; [reflexivity|]
    | |- FDr (abind (amodify RESTORE) _ _) => eapply FDr_bind_run; [reflexivity|]
    | |- FDr (abind _ _ _) => apply FDr_bind; [|]
    | |- FDr ((if ?b then _ else _) _) => destruct b
    | |- FDr (if ?b then _ else _) => destruct b
    | |- FDr (match match_copy ?wn ?st with _ => _ end) => destruct (match_copy wn st) as [[[? ?] ?] ?]
    | |- FDr ((match inflate_table ?a ?b ?c ?d ?e ?f ?g ?h with _ => _ end) _) => destruct (inflate_table a b c d e f g h) eqn:?IT
    | |- FDr (match inflate_table ?a ?b ?c ?d ?e ?f ?g ?h with _ => _ end) => destruct (inflate_table a b c d e f g h) eqn:?IT
    | |- FDr ((match ?x with _ => _ end) _) => destruct x
    | |- FDr (match ?x with _ => _ end) => destruct x
    | |- FDr (amodify RESTORE _) => apply restore_fd; fd_state
    | |- FDr (amodify _ _) => apply fast_fd; [cbn [w_s wset_s wset_c wset_r]; sacc; first [assumption | reflexivity] | fd_state]
    | |- FDr _ =>
        first [ solve [eauto 3 with fd nocore]
              | progress (cbv beta zeta delta [aret aleave areturn aget agets gs gc gr us uc ur BITS HOLD DROPBITS INITBITS BYTEBITS
                                              set_mode set_msg go_bad set_adler_check CRC2 CRC4 aux set_back add_back set_lens
                                              PULLBYTE crc_input NEEDBITS DECODE1 DECODE2]) ]
    end.
  Ltac fd := repeat fd_step.

  Hint Extern 1 (FD _) => fd_state : fd.

  Lemma NEEDBITS_k_fd : forall k n w, FD w -> FDr (NEEDBITS_k k n w).
  Proof. induction k as [|k IH]; intros n w (F1 & F2 & F3); cbn [NEEDBITS_k]; fd. Qed.
  Lemma NEEDBITS_fd : forall n w, FD w -> FDr (NEEDBITS n w).
  Proof. intros n w HF. unfold NEEDBITS. apply NEEDBITS_k_fd. exact HF. Qed.
  Hint Resolve NEEDBITS_fd : fd.

  Lemma DECODE_k_fd : forall k p index need w, FD w -> FDr (DECODE_k k p index need w).
  Proof. induction k as [|k IH]; intros p index need w (F1 & F2 & F3); cbn [DECODE_k]; fd. Qed.
  Lemma DECODE1_fd : forall p n w, FD w -> FDr (DECODE1 p n w).
  Proof. intros p n w HF. unfold DECODE1. apply DECODE_k_fd. exact HF. Qed.
  Lemma DECODE2_fd : forall p l w, FD w -> FDr (DECODE2 p l w).
  Proof. intros p l w HF. unfold DECODE2. apply DECODE_k_fd. exact HF. Qed.
  Hint Resolve DECODE1_fd DECODE2_fd : fd.

  Lemma lens_repeat_fd : forall copy len w, FD w -> FDr (lens_repeat copy len w).
  Proof.
    intros copy len [s c r] (F1 & F2 & F3). unfold lens_repeat, us, FDr. cbn [w_s w_c w_r wset_s].
    lazymatch goal with |- context [loopZ ?n ?st ?a] => destruct (loopZ n st a) as [[l h] cp] end.
    unfold FD. cbn [w_s w_c w_r] in *. sacc. exact (conj F1 (conj F2 F3)).
  Qed.
  Hint Resolve lens_repeat_fd : fd.

  Lemma arm_DONE_fd : forall w, FD w -> FDr (arm_DONE w).
  Proof. intros w (F1 & F2 & F3). unfold arm_DONE. fd. Qed.
  Hint Resolve arm_DONE_fd : fd.
  Lemma arm_LENGTH_fd : forall w, FD w -> FDr (arm_LENGTH w).
  Proof. intros w (F1 & F2 & F3). unfold arm_LENGTH. fd. Qed.
  Hint Resolve arm_LENGTH_fd : fd.
  Lemma arm_BAD_fd : forall w, FD w -> FDr (arm_BAD w).
  Proof. intros w (F1 & F2 & F3). unfold arm_BAD. fd. Qed.
  Hint Resolve arm_BAD_fd : fd.
  Lemma arm_LIT_fd : forall w, FD w -> FDr (arm_LIT w).
  Proof. intros w (F1 & F2 & F3). unfold arm_LIT. fd. Qed.
  Hint Resolve arm_LIT_fd : fd.
  Lemma arm_MATCH_fd : forall iv w, FD w -> FDr (arm_MATCH iv w).
  Proof. intros iv w (F1 & F2 & F3). unfold arm_MATCH. fd. Qed.
  Hint Resolve arm_MATCH_fd : fd.
  Lemma arm_DISTEXT_fd : forall iv w, FD w -> FDr (arm_DISTEXT iv w).
  Proof. intros iv w (F1 & F2 & F3). unfold arm_DISTEXT. fd. Qed.
  Hint Resolve arm_DISTEXT_fd : fd.
  Lemma arm_DIST_fd : forall iv w, FD w -> FDr (arm_DIST iv w).
  Proof. intros iv w (F1 & F2 & F3). unfold arm_DIST. fd. Qed.
  Hint Resolve arm_DIST_fd : fd.
  Lemma arm_LENEXT_fd : forall iv w, FD w -> FDr (arm_LENEXT iv w).
  Proof. intros iv w (F1 & F2 & F3). unfold arm_LENEXT. fd. Qed.
  Hint Resolve arm_LENEXT_fd : fd.
  Lemma arm_LEN_fd : forall iv w, is_mode (w_s w) = LEN -> FD w -> FDr (arm_LEN iv w).
  Proof. intros iv w E (F1 & F2 & F3). unfold arm_LEN. fd. Qed.
  Hint Resolve arm_LEN_fd : fd.
  Lemma arm_LEN__fd : forall iv w, FD w -> FDr (arm_LEN_ iv w).
  Proof. intros iv w (F1 & F2 & F3). unfold arm_LEN_, set_mode. eapply FDr_bind_run; [reflexivity|]. apply arm_LEN_fd; [reflexivity|fd_state]. Qed.
  Hint Resolve arm_LEN__fd : fd.
  Lemma codelens_body_fd : forall w, FD w -> FDr (codelens_body w).
  Proof. intros w (F1 & F2 & F3). unfold codelens_body. fd. Qed.
  Hint Resolve codelens_body_fd : fd.
  Lemma codelens_while_fd : forall k w, FD w -> FDr (codelens_while k w).
  Proof. induction k as [|k IH]; intros w (F1 & F2 & F3); cbn [codelens_while]; fd. Qed.
  Hint Resolve codelens_while_fd : fd.
  Lemma arm_CODELENS_fd : forall iv flush w, FD w -> FDr (arm_CODELENS iv flush w).
  Proof. intros iv flush w (F1 & F2 & F3). unfold arm_CODELENS. fd. Qed.
  Hint Resolve arm_CODELENS_fd : fd.
  Lemma lenlens_while1_fd : forall k w, FD w -> FDr (lenlens_while1 k w).
  Proof. induction k as [|k IH]; intros w (F1 & F2 & F3); cbn [lenlens_while1]; fd. Qed.
  Hint Resolve lenlens_while1_fd : fd.
  Lemma lenlens_while2_fd : forall k w, FD w -> FDr (lenlens_while2 k w).
  Proof. induction k as [|k IH]; intros w (F1 & F2 & F3); cbn [lenlens_while2]; fd. Qed.
  Hint Resolve lenlens_while2_fd : fd.
  Lemma arm_LENLENS_fd : forall iv flush w, FD w -> FDr (arm_LENLENS iv flush w).
  Proof. intros iv flush w (F1 & F2 & F3). unfold arm_LENLENS. fd. Qed.
  Hint Resolve arm_LENLENS_fd : fd.
  Lemma arm_TABLE_fd : forall iv flush w, FD w -> FDr (arm_TABLE iv flush w).
  Proof. intros iv flush w (F1 & F2 & F3). unfold arm_TABLE. fd. Qed.
  Hint Resolve arm_TABLE_fd : fd.
  Lemma arm_COPY_fd : forall w, FD w -> FDr (arm_COPY w).
  Proof. intros w (F1 & F2 & F3). unfold arm_COPY. fd. Qed.
  Hint Resolve arm_COPY_fd : fd.
  Lemma arm_COPY__fd : forall w, FD w -> FDr (arm_COPY_ w).
  Proof. intros w (F1 & F2 & F3). unfold arm_COPY_. fd. Qed.
  Hint Resolve arm_COPY__fd : fd.
  Lemma arm_STORED_fd : forall iv flush w, FD w -> FDr (arm_STORED iv flush w).
  Proof. intros iv flush w (F1 & F2 & F3). unfold arm_STORED. fd. Qed.
  Hint Resolve arm_STORED_fd : fd.
  Lemma arm_TYPEDO_fd : forall iv flush w, FD w -> FDr (arm_TYPEDO iv flush w).
  Proof. intros iv flush w (F1 & F2 & F3). unfold arm_TYPEDO. fd. Qed.
  Hint Resolve arm_TYPEDO_fd : fd.
  Lemma arm_TYPE_fd : forall iv flush w, FD w -> FDr (arm_TYPE iv flush w).
  Proof. intros iv flush w (F1 & F2 & F3). unfold arm_TYPE. fd. Qed.
  Hint Resolve arm_TYPE_fd : fd.
  Lemma arm_HCRC_fd : forall w, FD w -> FDr (arm_HCRC w).
  Proof. intros w (F1 & F2 & F3). unfold arm_HCRC. fd. Qed.
  Hint Resolve arm_HCRC_fd : fd.
  Lemma name_like_fd : forall fl w, FD w -> FDr (name_like fl w).
  Proof. intros fl w (F1 & F2 & F3). unfold name_like. fd. Qed.
  Hint Resolve name_like_fd : fd.
  Lemma arm_COMMENT_fd : forall w, FD w -> FDr (arm_COMMENT w).
  Proof. intros w (F1 & F2 & F3). unfold arm_COMMENT. fd. Qed.
  Hint Resolve arm_COMMENT_fd : fd.
  Lemma arm_NAME_fd : forall w, FD w -> FDr (arm_NAME w).
  Proof. intros w (F1 & F2 & F3). unfold arm_NAME. fd. Qed.
  Hint Resolve arm_NAME_fd : fd.
  Lemma arm_EXTRA_fd : forall w, FD w -> FDr (arm_EXTRA w).
  Proof. intros w (F1 & F2 & F3). unfold arm_EXTRA. fd. Qed.
  Hint Resolve arm_EXTRA_fd : fd.
  Lemma arm_EXLEN_fd : forall w, FD w -> FDr (arm_EXLEN w).
  Proof. intros w (F1 & F2 & F3). unfold arm_EXLEN. fd. Qed.
  Hint Resolve arm_EXLEN_fd : fd.
  Lemma arm_OS_fd : forall w, FD w -> FDr (arm_OS w).
  Proof. intros w (F1 & F2 & F3). unfold arm_OS. fd. Qed.
  Hint Resolve arm_OS_fd : fd.
  Lemma arm_TIME_fd : forall w, FD w -> FDr (arm_TIME w).
  Proof. intros w (F1 & F2 & F3). unfold arm_TIME. fd. Qed.
  Hint Resolve arm_TIME_fd : fd.
  Lemma arm_FLAGS_fd : forall w, FD w -> FDr (arm_FLAGS w).
  Proof. intros w (F1 & F2 & F3). unfold arm_FLAGS. fd. Qed.
  Hint Resolve arm_FLAGS_fd : fd.
  Lemma arm_HEAD_fd : forall iv w, FD w -> FDr (arm_HEAD iv w).
  Proof. intros iv w (F1 & F2 & F3). unfold arm_HEAD. fd. Qed.
  Hint Resolve arm_HEAD_fd : fd.
  Lemma arm_CHECK_fd : forall w, FD w -> FDr (arm_CHECK w).
  Proof. intros w (F1 & F2 & F3). unfold arm_CHECK. fd. Qed.
  Hint Resolve arm_CHECK_fd : fd.
  Lemma arm_MEM_fd : forall w, FD w -> FDr (arm_MEM w).
  Proof. intros w H. split; [exact H | intros XX; cbv in XX; discriminate XX]. Qed.
  Lemma arm_SYNC_fd : forall w, FD w -> FDr (arm_SYNC w).
  Proof. intros w H. split; [exact H | intros XX; cbv in XX; discriminate XX]. Qed.
End FrameD.

Definition ICKs (s : inflate_state) : Prop := is_mode s = DICT -> 0 <= is_check s < 2 ^ 32.

Definition ADs (s : inflate_state) (c : icall) : Prop := is_mode s = DICT -> ic_adler c = is_check s.
Definition DK (HD : Z) (w : iw) : Prop := is_havedict (w_s w) = HD /\ ICKs (w_s w) /\ ir_ret (w_r w) <> Z_NEED_DICT /\ ADs (w_s w) (w_c w).

Definition DKr (HD : Z) {A} (res : ares A) : Prop :=
  match res with
  | ARun _ w => FD HD w
  | ALeave w => FD HD w
  | ARet rc w => is_havedict (w_s w) = HD /\ ICKs (w_s w)
                /\ (rc = Z_NEED_DICT -> HD = 0 /\ is_mode (w_s w) = DICT /\ exists w1, w = RESTORE w1)
                /\ (rc <> Z_NEED_DICT -> is_mode (w_s w) <> DICT)
                /\ ADs (w_s w) (w_c w)
  end.

Lemma FDr_DKr : forall HD {A} (res : ares A), FDr HD res -> DKr HD res.
Proof.
  intros HD A [a w|w|rc w]; cbn [FDr DKr]; [intros H; exact H | intros H; exact H |].
  intros [(F1 & F2 & F3) NE]. split; [exact F1|]. split; [intros E; exfalso; exact (F2 E)|].
  split; [intros E; exfalso; exact (NE E)|]. split; [intros _; exact F2 | intros E; exfalso; exact (F2 E)].
Qed.

Lemma NEEDBITS_k_shape : forall k n s c r,
  exists r', NEEDBITS_k k n (mkW s c r) = ARun tt (mkW s c r') \/ NEEDBITS_k k n (mkW s c r) = ALeave (mkW s c r').
Proof.
  induction k as [|k IH]; intros n s c r.
  - exists r. left. reflexivity.
  - rewrite NEEDBITS_k_S. destruct (ir_bits r <? n).
    + destruct (ir_have r =? 0); [exists r; right; reflexivity | apply IH].
    + exists r. left. reflexivity.
Qed.

Section DispatchD.
  Variable flush : Z.

  Lemma arm_DICT_dk : forall HD s c r, is_mode s = DICT -> is_havedict s = HD -> 0 <= is_check s < 2 ^ 32 -> ir_ret r <> Z_NEED_DICT ->
    ic_adler c = is_check s ->
    DKr HD (arm_DICT ivar_ref flush (mkW s c r)).
  Proof.
    intros HD s c r E Hh Hc Hr Ha. unfold arm_DICT. unfold abind at 1. rewrite gs_eq. cbv beta.
    destruct (Z.eqb_spec (is_havedict s) 0) as [Z0|NZ].
    - unfold abind, amodify, areturn. cbn [DKr]. unfold RESTORE, ADs. cbn [w_s w_c w_r]. sacc.
      split; [exact Hh|]. split; [intros _; exact Hc|]. split.
      + intros _. split; [rewrite <- Hh; exact Z0|]. split; [exact E|].
        exists (mkW s (icset_total_in c (wrap64 (ic_total_in c + wrap32 (ir_in r - ir_have r)))) r).
        unfold RESTORE, wset_c. cbn. reflexivity.
      + split; [intros NE; exfalso; apply NE; reflexivity | intros _; exact Ha].
    - apply FDr_DKr. unfold set_adler_check, set_mode. rewrite !abind_assoc.
      eapply FDr_bind_run; [reflexivity|]. eapply FDr_bind_run; [reflexivity|]. eapply FDr_bind_run; [reflexivity|].
      apply arm_TYPE_fd. unfold FD. cbn [w_s w_r wset_s wset_c]. sacc. split; [exact Hh | split; [intros XX; cbv in XX; discriminate XX | exact Hr]].
  Qed.

  Lemma NEEDBITS_k_ret : forall k n s c r r',
    (NEEDBITS_k k n (mkW s c r) = ARun tt (mkW s c r') \/ NEEDBITS_k k n (mkW s c r) = ALeave (mkW s c r')) -> ir_ret r' = ir_ret r.
  Proof.
    induction k as [|k IH]; intros n s c r r' H.
    - cbn [NEEDBITS_k] in H. unfold aret in H. destruct H as [H|H]; [injection H as <-; reflexivity | discriminate H].
    - rewrite NEEDBITS_k_S in H. destruct (ir_bits r <? n).
      + destruct (ir_have r =? 0).
        * destruct H as [H|H]; [discriminate H | injection H as <-; reflexivity].
        * rewrite (IH n s c (pullr c r) r' H). unfold pullr. sacc. reflexivity.
      + destruct H as [H|H]; [injection H as <-; reflexivity | discriminate H].
  Qed.

  Lemma arm_DICTID_dk : forall HD s c r, is_mode s = DICTID -> is_havedict s = HD -> ir_ret r <> Z_NEED_DICT ->
    DKr HD (arm_DICTID ivar_ref flush (mkW s c r)).
  Proof.
    intros HD s c r E Hh Hr. unfold arm_DICTID. unfold NEEDBITS.
    destruct (NEEDBITS_k_shape 8 32 s c r) as [r1 HN1]. pose proof (NEEDBITS_k_ret 8 32 s c r r1 HN1) as ER.
    destruct HN1 as [HN|HN]; unfold abind at 1; rewrite HN.
    - unfold abind at 1. rewrite HOLD_eq. unfold abind at 1. rewrite set_adler_check_eq.
      unfold abind at 1. rewrite INITBITS_eq. unfold abind at 1. rewrite set_mode_eq.
      apply arm_DICT_dk; sacc; [reflexivity | exact Hh | apply ZSWAP32_range | rewrite ER; exact Hr | reflexivity].
    - cbn [DKr]. unfold FD. cbn [w_s w_r]. split; [exact Hh | split; [rewrite E; intros XX; cbv in XX; discriminate XX | rewrite ER; exact Hr]].
  Qed.

  Theorem dispatch_dk : forall HD w, DK HD w -> DKr HD (dispatch ivar_ref flush w).
  Proof.
    intros HD [s c r] (Hh & Hck & Hr & Ha). cbn [w_s w_c w_r] in Hh, Hck, Hr, Ha. unfold dispatch. unfold abind. rewrite gs_eq. cbv zeta.
    Ltac tryD Hh Hr lem := lazymatch goal with |- DKr _ ((if is_mode ?s =? ?M then _ else _) _) =>
      destruct (Z.eqb_spec (is_mode s) M) as [E|?NE];
      [apply FDr_DKr; apply lem; first [exact E | split; cbn [w_s w_r]; [exact Hh | split; [rewrite E; intros XX; cbv in XX; discriminate XX | exact Hr]]] |] end.
    tryD Hh Hr (arm_HEAD_fd HD ivar_ref). tryD Hh Hr (arm_FLAGS_fd HD). tryD Hh Hr (arm_TIME_fd HD). tryD Hh Hr (arm_OS_fd HD).
    tryD Hh Hr (arm_EXLEN_fd HD). tryD Hh Hr (arm_EXTRA_fd HD). tryD Hh Hr (arm_NAME_fd HD). tryD Hh Hr (arm_COMMENT_fd HD).
    tryD Hh Hr (arm_HCRC_fd HD).

    destruct (Z.eqb_spec (is_mode s) DICTID) as [E|NE9]; [exact (arm_DICTID_dk HD s c r E Hh Hr)|].
    destruct (Z.eqb_spec (is_mode s) DICT) as [E|NE10]; [exact (arm_DICT_dk HD s c r E Hh (Hck E) Hr (Ha E))|].
    tryD Hh Hr (arm_TYPE_fd HD ivar_ref flush). tryD Hh Hr (arm_TYPEDO_fd HD ivar_ref flush). tryD Hh Hr (arm_STORED_fd HD ivar_ref flush).
    tryD Hh Hr (arm_COPY__fd HD). tryD Hh Hr (arm_COPY_fd HD). tryD Hh Hr (arm_TABLE_fd HD ivar_ref flush).
    tryD Hh Hr (arm_LENLENS_fd HD ivar_ref flush). tryD Hh Hr (arm_CODELENS_fd HD ivar_ref flush).
    tryD Hh Hr (arm_LEN__fd HD ivar_ref). tryD Hh Hr (arm_LEN_fd HD ivar_ref). tryD Hh Hr (arm_LENEXT_fd HD ivar_ref).
    tryD Hh Hr (arm_DIST_fd HD ivar_ref). tryD Hh Hr (arm_DISTEXT_fd HD ivar_ref). tryD Hh Hr (arm_MATCH_fd HD ivar_ref).
    tryD Hh Hr (arm_LIT_fd HD). tryD Hh Hr (arm_CHECK_fd HD). tryD Hh Hr (arm_LENGTH_fd HD). tryD Hh Hr (arm_DONE_fd HD).
    tryD Hh Hr (arm_BAD_fd HD). tryD Hh Hr (arm_MEM_fd HD).
    apply FDr_DKr. apply arm_SYNC_fd. split; cbn [w_s w_r]; [exact Hh | exact (conj NE10 Hr)].
  Qed.

  Theorem inf_loop_dk : forall HD w, DK HD w -> 0 < 64 * (ic_avail_in (w_c w) + ic_avail_out (w_c w) + 64) ->
    let w' := snd (inf_loop ivar_ref flush w) in
    is_havedict (w_s w') = HD /\ ICKs (w_s w')
    /\ match fst (inf_loop ivar_ref flush w) with
       | SLeave => is_mode (w_s w') <> DICT /\ ir_ret (w_r w') <> Z_NEED_DICT
       | SRet rc => (rc = Z_NEED_DICT -> HD = 0 /\ is_mode (w_s w') = DICT /\ exists w1, w' = RESTORE w1)
                    /\ (rc <> Z_NEED_DICT -> is_mode (w_s w') <> DICT)
                    /\ ADs (w_s w') (w_c w')
       end.
  Proof.
    intros HD w HDK Hfuel. cbv zeta. unfold inf_loop. rewrite iterZ_step by exact Hfuel.
    pose proof (dispatch_dk HD w HDK) as D0.
    destruct (dispatch ivar_ref flush w) as [u w1|w1|rc w1]; cbn [DKr] in D0.
    - lazymatch goal with |- context [iterZ ?n ?step ?dflt w1] => pattern (iterZ n step dflt w1) end.
      lazymatch goal with |- ?Q _ => apply (RefInflateSafeFR.iterZ_ind2 (fun a => FD HD a) Q) end; [| | exact D0].
      + intros a (Ha1 & Ha2 & Ha3). pose proof (dispatch_dk HD a (conj Ha1 (conj (fun E => False_ind _ (Ha2 E)) (conj Ha3 (fun E => False_ind _ (Ha2 E)))))) as D.
        destruct (dispatch ivar_ref flush a) as [u' w'|w'|rc w']; cbn [fst snd DKr] in D |- *.
        * exact D.
        * destruct D as (D1 & D2 & D3). split; [exact D1|]. split; [intros E; exfalso; exact (D2 E) | exact (conj D2 D3)].
        * exact D.
      + intros a (Ha1 & Ha2 & Ha3). cbn [fst snd]. split; [exact Ha1|]. split; [intros E; exfalso; exact (Ha2 E) | exact (conj Ha2 Ha3)].
    - cbn [fst snd]. destruct D0 as (D1 & D2 & D3). split; [exact D1|]. split; [intros E; exfalso; exact (D2 E) | exact (conj D2 D3)].
    - cbn [fst snd]. exact D0.
  Qed.
End DispatchD.
