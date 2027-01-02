(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* W5W (pc-inflate           , the UBSan bridge,                s1): the U twin of                     md5                                  by                    (module paths to W5W / W5V / W5U, RtImageU, heap floor        , allocator words         /        ), then by hand where marked [U]. *)
(* W5N (                  , N6: gzip and auto-detect). NEW, model only. The inflate loop returns (SRet) only from
   DICT (Z_NEED_DICT), MEM (Z_MEM_ERROR) or the catch-all SYNC arm (Z_STREAM_ERROR), so the state it returns is never
   in a gzip header mode or BAD (NHB). The top uses it: a call that ends inside a gzip header ends by a leave.
   The per-arm walk follows Z/RefInflateEqB's FP frame (Frame section), with the result predicate RDr in place of FPr
   and no state invariant (the DICT / MEM / SYNC arms take their mode as a premise). *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZProg ubsan_halts.Z.ZIface
  ubsan_halts.Z.InflateState ubsan_halts.Z.Inftrees ubsan_halts.Z.InflateFast ubsan_halts.Z.InflateArms
  ubsan_halts.Z.Inflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefInflateSafeH
  ubsan_halts.Z.RefInflateSafeTY.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.Z.RefInflateA_HEAD.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5W.U.Zn_head0_pure.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

(** not a gzip header mode, not BAD *)
Definition NHB (m : Z) : Prop := ~ (FLAGS <= m <= HCRC) /\ m <> BAD.

Definition RDr {A} (res : ares A) : Prop :=
  match res with ARet _ w => NHB (is_mode (w_s w)) | _ => True end.

Section Rules.
  Context {A B : Type}.
  Lemma RDr_bind : forall (m : AM A) (f : A -> AM B) w,
    RDr (m w) -> (forall a w', RDr (f a w')) -> RDr (abind m f w).
  Proof. intros m f w Hm Hf. unfold abind. destruct (m w) as [a w'|w'|rc w']; [exact (Hf a w') | exact I | exact Hm]. Qed.
  Lemma RDr_bind_run : forall (m : AM A) (f : A -> AM B) w a w',
    m w = ARun a w' -> RDr (f a w') -> RDr (abind m f w).
  Proof. intros m f w a w' E H. unfold abind. rewrite E. exact H. Qed.
End Rules.

Lemma NHB_DICT : NHB DICT.
Proof. unfold NHB, DICT, FLAGS, HCRC, BAD. lia. Qed.
Lemma NHB_MEM : NHB MEM.
Proof. unfold NHB, MEM, FLAGS, HCRC, BAD. lia. Qed.

Create HintDb rd discriminated.

Ltac rd_step :=
  cbv beta zeta;
  lazymatch goal with
  | |- forall a w, _ => intros ? ?
  | |- RDr (ARun _ _) => exact I
  | |- RDr (ALeave _) => exact I
  | |- RDr (ARet _ _) =>
      cbn [RDr]; cbn [w_s w_c w_r wset_s wset_c wset_r RESTORE]; sacc;
      first [ assumption
            | match goal with H : is_mode _ = ?M |- NHB ?M2 => first [rewrite H | idtac] end; first [exact NHB_DICT | exact NHB_MEM | assumption] ]
  | |- RDr (abind (gs _) _ _) => eapply RDr_bind_run; [reflexivity|]
  | |- RDr (abind (gr _) _ _) => eapply RDr_bind_run; [reflexivity|]
  | |- RDr (abind (gc _) _ _) => eapply RDr_bind_run; [reflexivity|]
  | |- RDr (abind aget _ _) => eapply RDr_bind_run; [reflexivity|]
  | |- RDr (abind (BITS _) _ _) => eapply RDr_bind_run; [reflexivity|]
  | |- RDr (abind HOLD _ _) => eapply RDr_bind_run; [reflexivity|]
  | |- RDr (abind (us _) _ _) => eapply RDr_bind_run; [reflexivity|]
  | |- RDr (abind (uc _) _ _) => eapply RDr_bind_run; [reflexivity|]
  | |- RDr (abind (ur _) _ _) => eapply RDr_bind_run; [reflexivity|]
  | |- RDr (abind (amodify _) _ _) => eapply RDr_bind_run; [reflexivity|]
  | |- RDr (abind (set_mode _) _ _) => eapply RDr_bind_run; [reflexivity|]   (* DICTID: set_mode DICT ;; arm_DICT *)
  | |- RDr (abind _ _ _) => apply RDr_bind; [|]
  | |- RDr ((if ?b then _ else _) _) => destruct b
  | |- RDr (if ?b then _ else _) => destruct b
  | |- RDr ((match ?x with _ => _ end) _) => destruct x
  | |- RDr (match ?x with _ => _ end) => destruct x
  | |- RDr (amodify _ _) => exact I
  | |- RDr _ =>
      first [ solve [eauto 3 with rd nocore]
            | progress (cbv beta zeta delta [aret aleave areturn aget agets gs gc gr us uc ur BITS HOLD DROPBITS INITBITS BYTEBITS
                                            set_mode set_msg go_bad set_adler_check CRC2 CRC4 aux set_back add_back set_lens
                                            PULLBYTE crc_input NEEDBITS DECODE1 DECODE2]) ]
  end.
Ltac rd := repeat rd_step.

Lemma NEEDBITS_k_rd : forall k n w, RDr (NEEDBITS_k k n w).
Proof. induction k as [|k IH]; intros n w; cbn [NEEDBITS_k]; rd. Qed.
Lemma NEEDBITS_rd : forall n w, RDr (NEEDBITS n w).
Proof. intros n w. unfold NEEDBITS. apply NEEDBITS_k_rd. Qed.
Hint Resolve NEEDBITS_rd : rd.

Lemma DECODE_k_rd : forall k p index need w, RDr (DECODE_k k p index need w).
Proof. induction k as [|k IH]; intros p index need w; cbn [DECODE_k]; rd. Qed.
Lemma DECODE1_rd : forall p n w, RDr (DECODE1 p n w).
Proof. intros p n w. unfold DECODE1. apply DECODE_k_rd. Qed.
Lemma DECODE2_rd : forall p l w, RDr (DECODE2 p l w).
Proof. intros p l w. unfold DECODE2. apply DECODE_k_rd. Qed.
Hint Resolve DECODE1_rd DECODE2_rd : rd.

Lemma lens_repeat_rd : forall copy len w, RDr (lens_repeat copy len w).
Proof. intros copy len w. unfold lens_repeat, us. lazymatch goal with |- context [loopZ ?n ?st ?a] => destruct (loopZ n st a) as [[l h] cp] end. exact I. Qed.
Hint Resolve lens_repeat_rd : rd.

Lemma arm_DONE_rd : forall w, RDr (arm_DONE w).
Proof. intros w. unfold arm_DONE. rd. Qed.
Hint Resolve arm_DONE_rd : rd.
Lemma arm_LENGTH_rd : forall w, RDr (arm_LENGTH w).
Proof. intros w. unfold arm_LENGTH. rd. Qed.
Hint Resolve arm_LENGTH_rd : rd.
Lemma arm_CHECK_rd : forall w, RDr (arm_CHECK w).
Proof. intros w. unfold arm_CHECK. rd. Qed.
Hint Resolve arm_CHECK_rd : rd.
Lemma arm_BAD_rd : forall w, RDr (arm_BAD w).
Proof. intros w. unfold arm_BAD. rd. Qed.
Hint Resolve arm_BAD_rd : rd.
Lemma arm_LIT_rd : forall w, RDr (arm_LIT w).
Proof. intros w. unfold arm_LIT. rd. Qed.
Hint Resolve arm_LIT_rd : rd.
Lemma arm_MATCH_rd : forall iv w, RDr (arm_MATCH iv w).
Proof. intros iv w. unfold arm_MATCH. rd. Qed.
Hint Resolve arm_MATCH_rd : rd.
Lemma arm_DISTEXT_rd : forall iv w, RDr (arm_DISTEXT iv w).
Proof. intros iv w. unfold arm_DISTEXT. rd. Qed.
Hint Resolve arm_DISTEXT_rd : rd.
Lemma arm_DIST_rd : forall iv w, RDr (arm_DIST iv w).
Proof. intros iv w. unfold arm_DIST. rd. Qed.
Hint Resolve arm_DIST_rd : rd.
Lemma arm_LENEXT_rd : forall iv w, RDr (arm_LENEXT iv w).
Proof. intros iv w. unfold arm_LENEXT. rd. Qed.
Hint Resolve arm_LENEXT_rd : rd.
Lemma arm_LEN_rd : forall iv w, RDr (arm_LEN iv w).
Proof. intros iv w. unfold arm_LEN. rd. Qed.
Hint Resolve arm_LEN_rd : rd.
Lemma arm_LEN__rd : forall iv w, RDr (arm_LEN_ iv w).
Proof. intros iv w. unfold arm_LEN_. rd. Qed.
Hint Resolve arm_LEN__rd : rd.
Lemma codelens_body_rd : forall w, RDr (codelens_body w).
Proof. intros w. unfold codelens_body. rd. Qed.
Hint Resolve codelens_body_rd : rd.
Lemma codelens_while_rd : forall k w, RDr (codelens_while k w).
Proof. induction k as [|k IH]; intros w; cbn [codelens_while]; rd. Qed.
Hint Resolve codelens_while_rd : rd.
Lemma arm_CODELENS_rd : forall iv flush w, RDr (arm_CODELENS iv flush w).
Proof. intros iv flush w. unfold arm_CODELENS. rd. Qed.
Hint Resolve arm_CODELENS_rd : rd.
Lemma lenlens_while1_rd : forall k w, RDr (lenlens_while1 k w).
Proof. induction k as [|k IH]; intros w; cbn [lenlens_while1]; rd. Qed.
Hint Resolve lenlens_while1_rd : rd.
Lemma lenlens_while2_rd : forall k w, RDr (lenlens_while2 k w).
Proof. induction k as [|k IH]; intros w; cbn [lenlens_while2]; rd. Qed.
Hint Resolve lenlens_while2_rd : rd.
Lemma arm_LENLENS_rd : forall iv flush w, RDr (arm_LENLENS iv flush w).
Proof. intros iv flush w. unfold arm_LENLENS. rd. Qed.
Hint Resolve arm_LENLENS_rd : rd.
Lemma arm_TABLE_rd : forall iv flush w, RDr (arm_TABLE iv flush w).
Proof. intros iv flush w. unfold arm_TABLE. rd. Qed.
Hint Resolve arm_TABLE_rd : rd.
Lemma arm_COPY_rd : forall w, RDr (arm_COPY w).
Proof. intros w. unfold arm_COPY. rd. Qed.
Hint Resolve arm_COPY_rd : rd.
Lemma arm_COPY__rd : forall w, RDr (arm_COPY_ w).
Proof. intros w. unfold arm_COPY_. rd. Qed.
Hint Resolve arm_COPY__rd : rd.
Lemma arm_STORED_rd : forall iv flush w, RDr (arm_STORED iv flush w).
Proof. intros iv flush w. unfold arm_STORED. rd. Qed.
Hint Resolve arm_STORED_rd : rd.
Lemma arm_TYPEDO_rd : forall iv flush w, RDr (arm_TYPEDO iv flush w).
Proof. intros iv flush w. unfold arm_TYPEDO. rd. Qed.
Hint Resolve arm_TYPEDO_rd : rd.
Lemma arm_TYPE_rd : forall iv flush w, RDr (arm_TYPE iv flush w).
Proof. intros iv flush w. unfold arm_TYPE. rd. Qed.
Hint Resolve arm_TYPE_rd : rd.
Lemma arm_DICT_rd : forall iv flush w, is_mode (w_s w) = DICT -> RDr (arm_DICT iv flush w).
Proof. intros iv flush [s c r] HM. cbn [w_s] in HM. unfold arm_DICT. rd. Qed.
Hint Extern 1 (RDr (arm_DICT _ _ _)) =>
  apply arm_DICT_rd; cbn [w_s wset_s]; sacc; reflexivity : rd.
Lemma arm_DICTID_rd : forall iv flush w, RDr (arm_DICTID iv flush w).
Proof. intros iv flush [s c r]. unfold arm_DICTID. rd. Qed.
Hint Resolve arm_DICTID_rd : rd.
Lemma arm_HCRC_rd : forall w, RDr (arm_HCRC w).
Proof. intros w. unfold arm_HCRC. rd. Qed.
Hint Resolve arm_HCRC_rd : rd.
Lemma name_like_rd : forall fl w, RDr (name_like fl w).
Proof. intros fl w. unfold name_like. rd. Qed.
Hint Resolve name_like_rd : rd.
Lemma arm_COMMENT_rd : forall w, RDr (arm_COMMENT w).
Proof. intros w. unfold arm_COMMENT. rd. Qed.
Hint Resolve arm_COMMENT_rd : rd.
Lemma arm_NAME_rd : forall w, RDr (arm_NAME w).
Proof. intros w. unfold arm_NAME. rd. Qed.
Hint Resolve arm_NAME_rd : rd.
Lemma arm_EXTRA_rd : forall w, RDr (arm_EXTRA w).
Proof. intros w. unfold arm_EXTRA. rd. Qed.
Hint Resolve arm_EXTRA_rd : rd.
Lemma arm_EXLEN_rd : forall w, RDr (arm_EXLEN w).
Proof. intros w. unfold arm_EXLEN. rd. Qed.
Hint Resolve arm_EXLEN_rd : rd.
Lemma arm_OS_rd : forall w, RDr (arm_OS w).
Proof. intros w. unfold arm_OS. rd. Qed.
Hint Resolve arm_OS_rd : rd.
Lemma arm_TIME_rd : forall w, RDr (arm_TIME w).
Proof. intros w. unfold arm_TIME. rd. Qed.
Hint Resolve arm_TIME_rd : rd.
Lemma arm_FLAGS_rd : forall w, RDr (arm_FLAGS w).
Proof. intros w. unfold arm_FLAGS. rd. Qed.
Hint Resolve arm_FLAGS_rd : rd.
(** HEAD at ivar_ref, through the model's own HEAD equations (W5P RefInflateA_HEAD.arm_HEAD_eq; Zn_head0_pure's
    arm_HEAD_eq0 at the header window 0): every result past NEEDBITS is ARun. (The plain walk's Qed hung for 240 s.) *)
Lemma arm_HEAD_rd : forall s c r, RDr (arm_HEAD ivar_ref (mkW s c r)).
Proof.
  intros s c r. destruct (Z.eq_dec (is_wbits s) 0) as [W0|W0].
  - rewrite (arm_HEAD_eq0 s c r W0).
    destruct (is_wrap s =? 0); [exact I|].
    pose proof (NEEDBITS_rd 16 (mkW s c r)) as NR.
    destruct (NEEDBITS 16 (mkW s c r)) as [u [s1 c1 r1] | w1 | rc w1]; [| exact I| exact NR].
    unfold hd_res0, hd_zres0. cbv zeta. repeat match goal with |- RDr (if ?b then _ else _) => destruct b end; exact I.
  - rewrite (arm_HEAD_eq s c r W0).
    destruct (is_wrap s =? 0); [exact I|].
    pose proof (NEEDBITS_rd 16 (mkW s c r)) as NR.
    destruct (NEEDBITS 16 (mkW s c r)) as [u [s1 c1 r1] | w1 | rc w1]; [| exact I| exact NR].
    unfold hd_res, hd_zres. cbv zeta. repeat match goal with |- RDr (if ?b then _ else _) => destruct b end; exact I.
Qed.

Lemma dispatch_rd : forall flush s c r, RDr (dispatch ivar_ref flush (mkW s c r)).
Proof.
  intros flush s c r. unfold dispatch. unfold abind. rewrite gs_eq. cbv zeta.
  (* by name, mode by mode in dispatch's order (no hint search: it hung) *)
  Local Ltac dcase M lem := match goal with |- RDr ((if is_mode ?s =? _ then _ else _) _) =>
                              destruct (Z.eqb_spec (is_mode s) M) as [?E|?NE]; [apply lem|] end.
  dcase HEAD arm_HEAD_rd. dcase FLAGS arm_FLAGS_rd. dcase TIME arm_TIME_rd. dcase OS arm_OS_rd.
  dcase EXLEN arm_EXLEN_rd. dcase EXTRA arm_EXTRA_rd. dcase NAME arm_NAME_rd. dcase COMMENT arm_COMMENT_rd.
  dcase HCRC arm_HCRC_rd. dcase DICTID (arm_DICTID_rd ivar_ref flush).
  destruct (Z.eqb_spec (is_mode s) DICT) as [ED|NED]; [apply arm_DICT_rd; exact ED|].
  dcase TYPE (arm_TYPE_rd ivar_ref flush). dcase TYPEDO (arm_TYPEDO_rd ivar_ref flush). dcase STORED (arm_STORED_rd ivar_ref flush).
  dcase COPY_ arm_COPY__rd. dcase COPY arm_COPY_rd. dcase TABLE (arm_TABLE_rd ivar_ref flush). dcase LENLENS (arm_LENLENS_rd ivar_ref flush).
  dcase CODELENS (arm_CODELENS_rd ivar_ref flush). dcase LEN_ (arm_LEN__rd ivar_ref). dcase LEN (arm_LEN_rd ivar_ref).
  dcase LENEXT (arm_LENEXT_rd ivar_ref). dcase DIST (arm_DIST_rd ivar_ref). dcase DISTEXT (arm_DISTEXT_rd ivar_ref).
  dcase MATCH (arm_MATCH_rd ivar_ref). dcase LIT arm_LIT_rd.
  dcase CHECK arm_CHECK_rd. dcase LENGTH arm_LENGTH_rd. dcase DONE arm_DONE_rd. dcase BAD arm_BAD_rd.
  destruct (Z.eqb_spec (is_mode s) MEM) as [EM|NEM].
  - (* MEM *) unfold arm_MEM, areturn. cbn [RDr w_s]. rewrite EM. exact NHB_MEM.
  - (* SYNC: the catch-all, no listed mode *)
    unfold arm_SYNC, areturn. cbn [RDr w_s]. unfold NHB. split; [|assumption].
    (* lia over the 30 mode disequalities splits 2^30 ways (it hung): clear them first *)
    intros HR.
    assert (C8 : is_mode s = FLAGS \/ is_mode s = TIME \/ is_mode s = OS \/ is_mode s = EXLEN \/ is_mode s = EXTRA
                 \/ is_mode s = NAME \/ is_mode s = COMMENT \/ is_mode s = HCRC)
      by (clear - HR; unfold FLAGS, TIME, OS, EXLEN, EXTRA, NAME, COMMENT, HCRC in *; lia).
    destruct C8 as [X|[X|[X|[X|[X|[X|[X|X]]]]]]]; contradiction.
Qed.

Theorem inf_loop_ret_mode : forall flush w rc w', inf_loop ivar_ref flush w = (SRet rc, w') -> NHB (is_mode (w_s w')).
Proof.
  intros flush w rc w' E. unfold inf_loop in E.
  pose proof (iterZ_ind2 (fun _ : iw => True)
                (fun res : istop * iw => match res with (SRet _, w1) => NHB (is_mode (w_s w1)) | _ => True end)
                (fun w0 => match dispatch ivar_ref flush w0 with ARun _ w1 => inl w1 | ALeave w1 => inr (SLeave, w1) | ARet rc w1 => inr (SRet rc, w1) end)
                (fun w0 => (SLeave, w0))) as IND.
  specialize (IND ltac:(intros [s c r] _; pose proof (dispatch_rd flush s c r) as D;
                         destruct (dispatch ivar_ref flush (mkW s c r)) as [u w1|w1|rc1 w1]; cbn [RDr] in D; [exact I| exact I| exact D])
                  ltac:(intros a _; exact I)
                  (64 * (ic_avail_in (w_c w) + ic_avail_out (w_c w) + 64)) w I).
  rewrite E in IND. exact IND.
Qed.
