(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Z/InflateFrameIn.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths, names and numbers changed for zlib/example_dict_fuzzer. *)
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
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import InflateFrameIn.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Import ListNotations.
Local Open Scope Z_scope.

Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

Section FrameID.
  Variable TI0 : Z.
  Variable I0 : Z.
  Variable NI : Z.

  Local Abbreviation FI := (InflateFrameIn.FI TI0 I0 NI).
  Local Abbreviation FIR := (InflateFrameIn.FIR I0 NI).
  Definition FIRD (rc : Z) (w : iw) : Prop :=
    FIR w /\ - 2 ^ 31 <= rc < 2 ^ 31
    /\ (rc = Z_NEED_DICT -> ic_total_in (w_c w) = wrap64 (TI0 + wrap32 (ir_in (w_r w) - ic_avail_in (w_c w)))).
  Definition FIrD {A} (res : ares A) : Prop :=
    match res with ARun _ w => FI w | ALeave w => FI w | ARet rc w => FIRD rc w end.

  Section Rules.
    Context {A B : Type}.
    Lemma FPrD_bind : forall (m : AM A) (f : A -> AM B) w,
      FIrD (m w) -> (forall a w', FI w' -> FIrD (f a w')) -> FIrD (abind m f w).
    Proof. intros m f w Hm Hf. unfold abind. destruct (m w) as [a w'|w'|rc w']; [exact (Hf a w' Hm) | exact Hm | exact Hm]. Qed.
    Lemma FPrD_bind_run : forall (m : AM A) (f : A -> AM B) w a w',
      m w = ARun a w' -> FIrD (f a w') -> FIrD (abind m f w).
    Proof. intros m f w a w' E H. unfold abind. rewrite E. exact H. Qed.
  End Rules.

  Lemma restore_fid : forall w, FI w -> FIrD (amodify RESTORE w).
  Proof. intros [s c r] (F1 & F2 & F3 & F4). unfold FIrD, amodify, RESTORE, InflateFrameIn.FI. cbn [w_s w_c w_r] in *. sacc. repeat split; first [assumption | lia]. Qed.

  Lemma fast_fid : forall w, is_mode (w_s w) = LEN -> FI w -> FIrD (amodify (fun w0 => LOAD (inflate_fast (RESTORE w0))) w).
  Proof.
    intros [s c r] E (F1 & F2 & F3 & F4). cbn [w_s w_c w_r] in *. unfold FIrD, amodify, RESTORE. cbn [w_s w_c w_r].
    match goal with |- context [inflate_fast (mkW ?a ?b ?d)] =>
      rewrite (inflate_fast_eqo a b d); destruct (ff_loopo a b d) as [f mm] end.
    unfold ff_posto, LOAD. cbv zeta.
    destruct mm as [[md [mg|]]|]; cbn [w_s w_c w_r]; unfold wset_r, InflateFrameIn.FI; cbn [w_s w_c w_r]; sacc; repeat split; first [assumption | lia].
  Qed.

  Ltac fid_state :=
    first [ assumption
          | unfold InflateFrameIn.FI; cbn [w_s w_c w_r wset_s wset_c wset_r RESTORE]; unfold fixedtables; sacc; rewrite ?arr_len_set, ?arr_len_blit;
            repeat match goal with |- _ /\ _ => split end;
            first [ assumption | reflexivity | (intros XX; cbv in XX; discriminate XX)
                  | (unfold Z_OK, Z_STREAM_END, Z_DATA_ERROR, Z_MEM_ERROR, Z_NEED_DICT, Z_BUF_ERROR, Z_STREAM_ERROR; lia)
                  | lia
                  | match goal with IT : inflate_table _ _ _ _ _ _ _ _ = (?ret, _, _, _, _) |- _ =>
                      destruct (inflate_table_ret _ _ _ _ _ _ _ _ _ _ _ _ _ IT) as [E0 | [E0 | E0]]; rewrite E0; lia end
                  | match goal with H : is_mode ?s = _ |- is_mode ?s <> _ => rewrite H; intros XX; cbv in XX; discriminate XX end
                  | match goal with |- (if ?b then _ else _) <> _ => destruct b; intros XX; cbv in XX; discriminate XX end ] ].

  Create HintDb fid discriminated.

  Ltac fid_step :=
    cbv beta zeta;
    lazymatch goal with
    | |- forall a w, FI w -> _ => intros ? ? (?&?&?&?)
    | |- FIrD (ARun _ _) => unfold FIrD; fid_state
    | |- FIrD (ALeave _) => unfold FIrD; fid_state
    | |- FIrD (ARet _ _) => unfold FIrD, FIRD; split; [unfold InflateFrameIn.FIR; fid_state |];
        split; [unfold Z_OK, Z_STREAM_END, Z_DATA_ERROR, Z_MEM_ERROR, Z_NEED_DICT, Z_BUF_ERROR, Z_STREAM_ERROR; lia |];
        let HND := fresh "HND" in intros HND;
        first [ (unfold Z_OK, Z_STREAM_END, Z_DATA_ERROR, Z_MEM_ERROR, Z_NEED_DICT, Z_BUF_ERROR, Z_STREAM_ERROR in HND; lia)
              | (cbn [w_s w_c w_r wset_s wset_c wset_r RESTORE]; sacc;
                 repeat match goal with H : ic_total_in _ = TI0 |- _ => rewrite H end; reflexivity) ]
    | |- FIrD (abind (gs _) _ _) => eapply FPrD_bind_run; [reflexivity|]
    | |- FIrD (abind (gr _) _ _) => eapply FPrD_bind_run; [reflexivity|]
    | |- FIrD (abind (gc _) _ _) => eapply FPrD_bind_run; [reflexivity|]
    | |- FIrD (abind aget _ _) => eapply FPrD_bind_run; [reflexivity|]
    | |- FIrD (abind (BITS _) _ _) => eapply FPrD_bind_run; [reflexivity|]
    | |- FIrD (abind HOLD _ _) => eapply FPrD_bind_run; [reflexivity|]
    | |- FIrD (abind (us _) _ _) => eapply FPrD_bind_run; [reflexivity|]
    | |- FIrD (abind (uc _) _ _) => eapply FPrD_bind_run; [reflexivity|]
    | |- FIrD (abind (ur _) _ _) => eapply FPrD_bind_run; [reflexivity|]
    | |- FIrD (abind (amodify RESTORE) _ _) => eapply FPrD_bind_run; [reflexivity|]
    | |- FIrD (abind _ _ _) => apply FPrD_bind; [|]
    | |- FIrD ((if ?b then _ else _) _) => destruct b
    | |- FIrD (if ?b then _ else _) => destruct b
    | |- FIrD (match match_copy ?wn ?st with _ => _ end) => destruct (match_copy wn st) as [[[? ?] ?] ?]
    | |- FIrD ((match inflate_table ?a ?b ?c ?d ?e ?f ?g ?h with _ => _ end) _) => destruct (inflate_table a b c d e f g h) eqn:?IT
    | |- FIrD (match inflate_table ?a ?b ?c ?d ?e ?f ?g ?h with _ => _ end) => destruct (inflate_table a b c d e f g h) eqn:?IT
    | |- FIrD ((match ?x with _ => _ end) _) => destruct x
    | |- FIrD (match ?x with _ => _ end) => destruct x
    | |- FIrD (amodify RESTORE _) => apply restore_fid; fid_state
    | |- FIrD (amodify _ _) => apply fast_fid; [cbn [w_s wset_s wset_c wset_r]; sacc; first [assumption | reflexivity] | fid_state]
    | |- FIrD _ =>
        first [ solve [eauto 3 with fid nocore]
              | progress (cbv beta zeta delta [aret aleave areturn aget agets gs gc gr us uc ur BITS HOLD DROPBITS INITBITS BYTEBITS
                                              set_mode set_msg go_bad set_adler_check CRC2 CRC4 aux set_back add_back set_lens
                                              PULLBYTE crc_input NEEDBITS DECODE1 DECODE2]) ]
    end.
  Ltac fid := repeat fid_step.

  Hint Extern 1 (FI _) => fid_state : fid.

  Lemma NEEDBITS_k_fid : forall k n w, FI w -> FIrD (NEEDBITS_k k n w).
  Proof. induction k as [|k IH]; intros n w (F1 & F2 & F3 & F4); cbn [NEEDBITS_k]; fid. Qed.
  Lemma NEEDBITS_fid : forall n w, FI w -> FIrD (NEEDBITS n w).
  Proof. intros n w HF. unfold NEEDBITS. apply NEEDBITS_k_fid. exact HF. Qed.
  Hint Resolve NEEDBITS_fid : fid.

  Lemma DECODE_k_fid : forall k p index need w, FI w -> FIrD (DECODE_k k p index need w).
  Proof. induction k as [|k IH]; intros p index need w (F1 & F2 & F3 & F4); cbn [DECODE_k]; fid. Qed.
  Lemma DECODE1_fid : forall p n w, FI w -> FIrD (DECODE1 p n w).
  Proof. intros p n w HF. unfold DECODE1. apply DECODE_k_fid. exact HF. Qed.
  Lemma DECODE2_fid : forall p l w, FI w -> FIrD (DECODE2 p l w).
  Proof. intros p l w HF. unfold DECODE2. apply DECODE_k_fid. exact HF. Qed.
  Hint Resolve DECODE1_fid DECODE2_fid : fid.

  Lemma lens_repeat_fid : forall copy len w, FI w -> FIrD (lens_repeat copy len w).
  Proof.
    intros copy len [s c r] (F1 & F2 & F3 & F4). unfold lens_repeat, us, FIrD. cbn [w_s w_c w_r wset_s].
    lazymatch goal with |- context [loopZ ?n ?st ?a] => destruct (loopZ n st a) as [[l h] cp] end.
    unfold InflateFrameIn.FI. cbn [w_s w_c w_r] in *. sacc. repeat split; first [assumption | lia].
  Qed.
  Hint Resolve lens_repeat_fid : fid.

  Lemma arm_DONE_fid : forall w, FI w -> FIrD (arm_DONE w).
  Proof. intros w (F1 & F2 & F3 & F4). unfold arm_DONE. fid. Qed.
  Hint Resolve arm_DONE_fid : fid.
  Lemma arm_LENGTH_fid : forall w, FI w -> FIrD (arm_LENGTH w).
  Proof. intros w (F1 & F2 & F3 & F4). unfold arm_LENGTH. fid. Qed.
  Hint Resolve arm_LENGTH_fid : fid.
  Lemma arm_BAD_fid : forall w, FI w -> FIrD (arm_BAD w).
  Proof. intros w (F1 & F2 & F3 & F4). unfold arm_BAD. fid. Qed.
  Hint Resolve arm_BAD_fid : fid.
  Lemma arm_LIT_fid : forall w, FI w -> FIrD (arm_LIT w).
  Proof. intros w (F1 & F2 & F3 & F4). unfold arm_LIT. fid. Qed.
  Hint Resolve arm_LIT_fid : fid.
  Lemma arm_MATCH_fid : forall iv w, FI w -> FIrD (arm_MATCH iv w).
  Proof. intros iv w (F1 & F2 & F3 & F4). unfold arm_MATCH. fid. Qed.
  Hint Resolve arm_MATCH_fid : fid.
  Lemma arm_DISTEXT_fid : forall iv w, FI w -> FIrD (arm_DISTEXT iv w).
  Proof. intros iv w (F1 & F2 & F3 & F4). unfold arm_DISTEXT. fid. Qed.
  Hint Resolve arm_DISTEXT_fid : fid.
  Lemma arm_DIST_fid : forall iv w, FI w -> FIrD (arm_DIST iv w).
  Proof. intros iv w (F1 & F2 & F3 & F4). unfold arm_DIST. fid. Qed.
  Hint Resolve arm_DIST_fid : fid.
  Lemma arm_LENEXT_fid : forall iv w, FI w -> FIrD (arm_LENEXT iv w).
  Proof. intros iv w (F1 & F2 & F3 & F4). unfold arm_LENEXT. fid. Qed.
  Hint Resolve arm_LENEXT_fid : fid.
  Lemma arm_LEN_fid : forall iv w, is_mode (w_s w) = LEN -> FI w -> FIrD (arm_LEN iv w).
  Proof. intros iv w E (F1 & F2 & F3 & F4). unfold arm_LEN. fid. Qed.
  Hint Resolve arm_LEN_fid : fid.
  Lemma arm_LEN__fid : forall iv w, FI w -> FIrD (arm_LEN_ iv w).
  Proof. intros iv w (F1 & F2 & F3 & F4). unfold arm_LEN_, set_mode. eapply FPrD_bind_run; [reflexivity|]. apply arm_LEN_fid; [reflexivity|fid_state]. Qed.
  Hint Resolve arm_LEN__fid : fid.
  Lemma codelens_body_fid : forall w, FI w -> FIrD (codelens_body w).
  Proof. intros w (F1 & F2 & F3 & F4). unfold codelens_body. fid. Qed.
  Hint Resolve codelens_body_fid : fid.
  Lemma codelens_while_fid : forall k w, FI w -> FIrD (codelens_while k w).
  Proof. induction k as [|k IH]; intros w (F1 & F2 & F3 & F4); cbn [codelens_while]; fid. Qed.
  Hint Resolve codelens_while_fid : fid.
  Lemma arm_CODELENS_fid : forall iv flush w, FI w -> FIrD (arm_CODELENS iv flush w).
  Proof. intros iv flush w (F1 & F2 & F3 & F4). unfold arm_CODELENS. fid. Qed.
  Hint Resolve arm_CODELENS_fid : fid.
  Lemma lenlens_while1_fid : forall k w, FI w -> FIrD (lenlens_while1 k w).
  Proof. induction k as [|k IH]; intros w (F1 & F2 & F3 & F4); cbn [lenlens_while1]; fid. Qed.
  Hint Resolve lenlens_while1_fid : fid.
  Lemma lenlens_while2_fid : forall k w, FI w -> FIrD (lenlens_while2 k w).
  Proof. induction k as [|k IH]; intros w (F1 & F2 & F3 & F4); cbn [lenlens_while2]; fid. Qed.
  Hint Resolve lenlens_while2_fid : fid.
  Lemma arm_LENLENS_fid : forall iv flush w, FI w -> FIrD (arm_LENLENS iv flush w).
  Proof. intros iv flush w (F1 & F2 & F3 & F4). unfold arm_LENLENS. fid. Qed.
  Hint Resolve arm_LENLENS_fid : fid.
  Lemma arm_TABLE_fid : forall iv flush w, FI w -> FIrD (arm_TABLE iv flush w).
  Proof. intros iv flush w (F1 & F2 & F3 & F4). unfold arm_TABLE. fid. Qed.
  Hint Resolve arm_TABLE_fid : fid.
  Lemma arm_COPY_fid : forall w, FI w -> FIrD (arm_COPY w).
  Proof. intros w (F1 & F2 & F3 & F4). unfold arm_COPY. fid. Qed.
  Hint Resolve arm_COPY_fid : fid.
  Lemma arm_COPY__fid : forall w, FI w -> FIrD (arm_COPY_ w).
  Proof. intros w (F1 & F2 & F3 & F4). unfold arm_COPY_. fid. Qed.
  Hint Resolve arm_COPY__fid : fid.
  Lemma arm_STORED_fid : forall iv flush w, FI w -> FIrD (arm_STORED iv flush w).
  Proof. intros iv flush w (F1 & F2 & F3 & F4). unfold arm_STORED. fid. Qed.
  Hint Resolve arm_STORED_fid : fid.
  Lemma arm_TYPEDO_fid : forall iv flush w, FI w -> FIrD (arm_TYPEDO iv flush w).
  Proof. intros iv flush w (F1 & F2 & F3 & F4). unfold arm_TYPEDO. fid. Qed.
  Hint Resolve arm_TYPEDO_fid : fid.
  Lemma arm_TYPE_fid : forall iv flush w, FI w -> FIrD (arm_TYPE iv flush w).
  Proof. intros iv flush w (F1 & F2 & F3 & F4). unfold arm_TYPE. fid. Qed.
  Hint Resolve arm_TYPE_fid : fid.
  Lemma arm_DICT_fid : forall iv flush w, FI w -> FIrD (arm_DICT iv flush w).
  Proof. intros iv flush w (F1 & F2 & F3 & F4). unfold arm_DICT. fid. Qed.
  Hint Resolve arm_DICT_fid : fid.
  Lemma arm_DICTID_fid : forall iv flush w, FI w -> FIrD (arm_DICTID iv flush w).
  Proof. intros iv flush w (F1 & F2 & F3 & F4). unfold arm_DICTID. fid. Qed.
  Hint Resolve arm_DICTID_fid : fid.
  Lemma arm_HCRC_fid : forall w, FI w -> FIrD (arm_HCRC w).
  Proof. intros w (F1 & F2 & F3 & F4). unfold arm_HCRC. fid. Qed.
  Hint Resolve arm_HCRC_fid : fid.
  Lemma name_like_fid : forall fl w, FI w -> FIrD (name_like fl w).
  Proof. intros fl w (F1 & F2 & F3 & F4). unfold name_like. fid. Qed.
  Hint Resolve name_like_fid : fid.
  Lemma arm_COMMENT_fid : forall w, FI w -> FIrD (arm_COMMENT w).
  Proof. intros w (F1 & F2 & F3 & F4). unfold arm_COMMENT. fid. Qed.
  Hint Resolve arm_COMMENT_fid : fid.
  Lemma arm_NAME_fid : forall w, FI w -> FIrD (arm_NAME w).
  Proof. intros w (F1 & F2 & F3 & F4). unfold arm_NAME. fid. Qed.
  Hint Resolve arm_NAME_fid : fid.
  Lemma arm_EXTRA_fid : forall w, FI w -> FIrD (arm_EXTRA w).
  Proof. intros w (F1 & F2 & F3 & F4). unfold arm_EXTRA. fid. Qed.
  Hint Resolve arm_EXTRA_fid : fid.
  Lemma arm_EXLEN_fid : forall w, FI w -> FIrD (arm_EXLEN w).
  Proof. intros w (F1 & F2 & F3 & F4). unfold arm_EXLEN. fid. Qed.
  Hint Resolve arm_EXLEN_fid : fid.
  Lemma arm_OS_fid : forall w, FI w -> FIrD (arm_OS w).
  Proof. intros w (F1 & F2 & F3 & F4). unfold arm_OS. fid. Qed.
  Hint Resolve arm_OS_fid : fid.
  Lemma arm_TIME_fid : forall w, FI w -> FIrD (arm_TIME w).
  Proof. intros w (F1 & F2 & F3 & F4). unfold arm_TIME. fid. Qed.
  Hint Resolve arm_TIME_fid : fid.
  Lemma arm_FLAGS_fid : forall w, FI w -> FIrD (arm_FLAGS w).
  Proof. intros w (F1 & F2 & F3 & F4). unfold arm_FLAGS. fid. Qed.
  Hint Resolve arm_FLAGS_fid : fid.
  Lemma arm_HEAD_fid : forall iv w, FI w -> FIrD (arm_HEAD iv w).
  Proof. intros iv w (F1 & F2 & F3 & F4). unfold arm_HEAD. fid. Qed.
  Hint Resolve arm_HEAD_fid : fid.
  Lemma arm_CHECK_fid : forall w, FI w -> FIrD (arm_CHECK w).
  Proof. intros w (F1 & F2 & F3 & F4). unfold arm_CHECK. fid. Qed.
  Hint Resolve arm_CHECK_fid : fid.
End FrameID.

Section LoopID.
  Variable TI0 : Z.
  Variable I0 : Z.
  Variable NI : Z.
  Variable flush : Z.
  Local Abbreviation FI := (InflateFrameIn.FI TI0 I0 NI).
  Local Abbreviation FIrD := (@FIrD TI0 I0 NI).
  Local Abbreviation FIR := (InflateFrameIn.FIR I0 NI).
  Local Abbreviation FIRD := (FIRD TI0 I0 NI).

  Lemma arm_MEM_fid : forall w, FI w -> FIrD (arm_MEM w).
  Proof. intros w H. split; [exact (InflateFrameIn.FI_FIR TI0 I0 NI w H) |]. split; [unfold Z_MEM_ERROR; lia |].
    intros HND. unfold Z_MEM_ERROR, Z_NEED_DICT in HND. lia. Qed.
  Lemma arm_SYNC_fid : forall w, FI w -> FIrD (arm_SYNC w).
  Proof. intros w H. split; [exact (InflateFrameIn.FI_FIR TI0 I0 NI w H) |]. split; [unfold Z_STREAM_ERROR; lia |].
    intros HND. unfold Z_STREAM_ERROR, Z_NEED_DICT in HND. lia. Qed.

  Theorem dispatch_fid : forall w, FI w -> FIrD (dispatch ivar_ref flush w).
  Proof.
    intros [s c r] HF. unfold dispatch. unfold abind. rewrite gs_eq. cbv zeta.
    Ltac tryI HF lem := lazymatch goal with |- InflateFrameInD.FIrD _ _ _ ((if is_mode ?s =? ?M then _ else _) _) =>
      destruct (Z.eqb_spec (is_mode s) M) as [E|?NE]; [apply lem; first [exact E | exact HF] |] end.
    tryI HF (arm_HEAD_fid TI0 I0 NI ivar_ref). tryI HF (arm_FLAGS_fid TI0 I0 NI). tryI HF (arm_TIME_fid TI0 I0 NI). tryI HF (arm_OS_fid TI0 I0 NI).
    tryI HF (arm_EXLEN_fid TI0 I0 NI). tryI HF (arm_EXTRA_fid TI0 I0 NI). tryI HF (arm_NAME_fid TI0 I0 NI). tryI HF (arm_COMMENT_fid TI0 I0 NI).
    tryI HF (arm_HCRC_fid TI0 I0 NI). tryI HF (arm_DICTID_fid TI0 I0 NI ivar_ref flush). tryI HF (arm_DICT_fid TI0 I0 NI ivar_ref flush).
    tryI HF (arm_TYPE_fid TI0 I0 NI ivar_ref flush). tryI HF (arm_TYPEDO_fid TI0 I0 NI ivar_ref flush). tryI HF (arm_STORED_fid TI0 I0 NI ivar_ref flush).
    tryI HF (arm_COPY__fid TI0 I0 NI). tryI HF (arm_COPY_fid TI0 I0 NI). tryI HF (arm_TABLE_fid TI0 I0 NI ivar_ref flush).
    tryI HF (arm_LENLENS_fid TI0 I0 NI ivar_ref flush). tryI HF (arm_CODELENS_fid TI0 I0 NI ivar_ref flush).
    tryI HF (arm_LEN__fid TI0 I0 NI ivar_ref). tryI HF (arm_LEN_fid TI0 I0 NI ivar_ref). tryI HF (arm_LENEXT_fid TI0 I0 NI ivar_ref).
    tryI HF (arm_DIST_fid TI0 I0 NI ivar_ref). tryI HF (arm_DISTEXT_fid TI0 I0 NI ivar_ref). tryI HF (arm_MATCH_fid TI0 I0 NI ivar_ref).
    tryI HF (arm_LIT_fid TI0 I0 NI). tryI HF (arm_CHECK_fid TI0 I0 NI). tryI HF (arm_LENGTH_fid TI0 I0 NI). tryI HF (arm_DONE_fid TI0 I0 NI).
    tryI HF (arm_BAD_fid TI0 I0 NI). tryI HF arm_MEM_fid.
    exact (arm_SYNC_fid _ HF).
  Qed.

  Theorem inf_loop_fid : forall w, FI w ->
    match fst (inf_loop ivar_ref flush w) with
    | SRet rc => FIRD rc (snd (inf_loop ivar_ref flush w))
    | SLeave => FI (snd (inf_loop ivar_ref flush w))
    end.
  Proof.
    intros w HF. unfold inf_loop.
    apply (RefInflateSafeFR.iterZ_ind2 (fun a => FI a)
             (fun b : istop * iw => match fst b with SRet rc => FIRD rc (snd b) | SLeave => FI (snd b) end));
      [| intros a Ha; exact Ha | exact HF].
    intros a Ha. pose proof (dispatch_fid a Ha) as D. destruct (dispatch ivar_ref flush a) as [u w'|w'|rc w']; cbn [fst snd].
    - exact D.
    - exact D.
    - exact D.
  Qed.
End LoopID.
