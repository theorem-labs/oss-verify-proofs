(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Z/RefInflateEqB.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)

From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import Bool.
From Stdlib Require Import Lia.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Z Require Import ZProg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Z Require Import InflateState.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Z Require Import Inftrees.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Z Require Import InflateFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Z Require Import InflateArms.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Z Require Import Inflate.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Z Require Import InftreesCoverage.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Z Require Import ModelRel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Z Require Import AdlerModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Z Require Import RefZApi.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Z Require Import RefInflateRel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Z Require Import RefUpdWin1.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Z Require Import RefInflate_runA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Z Require Import RefInflateCalleeSpec2.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Z Require Import RefInflateSafeD.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Z Require Import RefInflateSafeT.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Z Require Import RefInflateSafeH.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Z Require Import RefInflateSafeK.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Z Require Import RefInflateSafeS1.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Z Require Import RefInflateSafeS2.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Z Require Import RefInflateSafeS3.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Z Require Import RefInflateSafeFR.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Z Require Import RefInflateSafeTY.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Z Require Import RefInflateEqD.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Z Require Import RefInflateEqF.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Z Require Import RefInflateEqS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_RefInflateEqB () := KReplay.lz_vm "##v'I99OSSVerify6Proofs4zlib;gzio_fuzzer3libDubsan_halts_any_exit1Z<InflateState8ivariant00!s}o2iw00C:!sw`=Ref!sz&EqB5Frame2FPI47Corelib4Init5Logic3and00!sA82eq!s@/7Numbers7BinNums1Z00C!upa6ZIface7arr_lenC!vfn9ic_outbuf!s|o3w_c!svo<ic_total_out!t#o6ir!sys3w_rC!yY8no!t7p7is_mode!u3rs!svpMEM!svo4SYNC!~Uv3FPr!~;29Datatypes4unit!}{d;!tB&Arms8arm_HEAD!uAv<FPr_bind_run!#6qn=i!s3%_state!v-d!#7u0gs!wE=bool!t=rAMC56Stdlib6ZArith6BinInt1Z3eqb!}]swrapK!#8p>1!ysoset!~wt6TYPEDO!syo5abind!uooNEEDBITS!w1@2!sD=8positive!sKI3!u2n4HOLDC!{i<andb!sD=negb!{6<4land!uEG1!xKo8is_wbit!#9Do2u!sup:iset!ttu4aretK!#9C@1!u>ucheck!s}o;icrc32_init!{PoCRC2!~ToINITBITS!#4JoFLAGS!ulo!tp$!y';3or!}w=6modulo!t[b!#Jb%6wrap64!#;D<add!t8i5shl32!uL=shiftr!w%n6go_ba!u4jJMSG_incorrect_header!|rh!t/&:Z_DEFLATED!swiNMSG_unknown_compression_metho!#<VoDROP!{6$!y\<ltb!uLiG!wN%valid_window_size!uEn3aux!#3Bn9iset_dmax!#83tflags!urn?set_adl!{Bj!#JN1!t#$!#98h!#Ec0DICTID!syo4TYPEK!#Z}:1!#M^n4ares00K!syt1K!#]P;1!#W876eq_ind!#]l75False!#]o>!#Dh+!#^V84True00K!sB=!td99!tH$_!#J:d!}L6!#M,swset_s!#Tuu8!#Tu&!t&v;!#M?&_fp!v+o7ir_hol!w~p:!#E\%up!s}p8is!#5H$!#Hw<list02!#:eh5wrap8!t:B!#J3qrset_!#LKr!s}&!xTs!|V%!#D<n5BITSv!tru!#iNo9icset_msg!s|o3BA!#E&i6wrap!#I;=3su!#^jqr!zpt6iv_!#Chq;!w}%adler".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

Lemma match_copy_len : forall win ob put from copy,
  arr_len (fst (fst (fst (match_copy win (ob, put, from, copy))))) = arr_len ob.
Proof.
  intros. unfold match_copy. cbn [snd].
  apply (loopZ_ind (fun st : arr * Z * fromptr * Z => arr_len (fst (fst (fst st))) = arr_len ob)); [|reflexivity].
  intros [[[o p] f] c] H. cbn [fst snd] in *. rewrite arr_len_set. exact H.
Qed.

Section Frame.
  Variable NO : Z.
Variable T0 : Z.
Variable O0 : Z.

  Definition FP (w : iw) : Prop :=
    arr_len (ic_outbuf (w_c w)) = NO /\ ic_total_out (w_c w) = T0 /\ ir_out (w_r w) = O0
    /\ is_mode (w_s w) <> MEM /\ is_mode (w_s w) <> SYNC.

  Definition RETOK (rc : Z) (w : iw) : Prop := rc = Z_NEED_DICT /\ ic_next_out (w_c w) = ir_put (w_r w).
  Definition FPr {A} (res : ares A) : Prop :=
    match res with ARun _ w => FP w | ALeave w => FP w | ARet rc w => FP w /\ RETOK rc w end.

  Section Rules.
    Context {A B : Type}.
    Lemma FPr_bind : forall (m : AM A) (f : A -> AM B) w,
      FPr (m w) -> (forall a w', FP w' -> FPr (f a w')) -> FPr (abind m f w).
    Proof. intros m f w Hm Hf. unfold abind. destruct (m w) as [a w'|w'|rc w']; [exact (Hf a w' Hm) | exact Hm | exact Hm]. Qed.
    Lemma FPr_bind_run : forall (m : AM A) (f : A -> AM B) w a w',
      m w = ARun a w' -> FPr (f a w') -> FPr (abind m f w).
    Proof. intros m f w a w' E H. unfold abind. rewrite E. exact H. Qed.
  End Rules.

  Lemma restore_fp : forall w, FP w -> FPr (amodify RESTORE w).
  Proof. intros [s c r] (F1 & F2 & F3 & F4 & F5). unfold FPr, amodify, RESTORE, FP. cbn [w_s w_c w_r] in *. sacc. repeat split; assumption. Qed.

  Lemma fast_fp : forall w, is_mode (w_s w) = LEN -> FP w -> FPr (amodify (fun w0 => LOAD (inflate_fast (RESTORE w0))) w).
  Proof.
    intros [s c r] E (F1 & F2 & F3 & F4 & F5). cbn [w_s w_c w_r] in *. unfold FPr, amodify, RESTORE. cbn [w_s w_c w_r].
    match goal with |- context [inflate_fast (mkW ?a ?b ?d)] =>
      pose proof (inflate_fast_frame_proof a b d) as FR; cbv zeta in FR; destruct FR as (_ & FRL & _); revert FRL;
      rewrite (inflate_fast_eqo a b d); pose proof (ff_loopo_mode a b d) as HM; destruct (ff_loopo a b d) as [f mm] end.
    cbn [snd] in HM. unfold ff_posto, LOAD. cbv zeta.
    destruct mm as [[md [mg|]]|]; cbn [w_s w_c w_r]; unfold wset_r, FP; cbn [w_s w_c w_r]; sacc; rewrite F1; intros FRL.
    - destruct HM as [-> | ->]; (repeat split; [exact FRL | exact F2 | exact F3 | discriminate | discriminate]).
    - destruct HM as [-> | ->]; (repeat split; [exact FRL | exact F2 | exact F3 | discriminate | discriminate]).
    - repeat split; [exact FRL | exact F2 | exact F3 | exact F4 | exact F5].
  Qed.

  Ltac fp_state :=
    first [ assumption
          | unfold FP; cbn [w_s w_c w_r wset_s wset_c wset_r RESTORE]; unfold fixedtables; sacc; rewrite ?arr_len_set, ?arr_len_blit;
            repeat match goal with |- _ /\ _ => split end;
            first [ assumption | reflexivity | (intros XX; cbv in XX; discriminate XX)
                  | match goal with H : is_mode ?s = _ |- is_mode ?s <> _ => rewrite H; intros XX; cbv in XX; discriminate XX end
                  | match goal with |- (if ?b then _ else _) <> _ => destruct b; intros XX; cbv in XX; discriminate XX end ] ].

  Create HintDb fp discriminated.

  Ltac fp_step :=
    cbv beta zeta;
    lazymatch goal with
    | |- forall a w, FP w -> _ => intros ? ? (?&?&?&?&?)
    | |- FPr (ARun _ _) => unfold FPr; fp_state
    | |- FPr (ALeave _) => unfold FPr; fp_state
    | |- FPr (ARet _ _) => unfold FPr; split; [fp_state | split; [reflexivity | cbn [w_c w_r wset_s wset_c wset_r RESTORE]; sacc; reflexivity]]
    | |- FPr (abind (gs _) _ _) => eapply FPr_bind_run; [reflexivity|]
    | |- FPr (abind (gr _) _ _) => eapply FPr_bind_run; [reflexivity|]
    | |- FPr (abind (gc _) _ _) => eapply FPr_bind_run; [reflexivity|]
    | |- FPr (abind aget _ _) => eapply FPr_bind_run; [reflexivity|]
    | |- FPr (abind (BITS _) _ _) => eapply FPr_bind_run; [reflexivity|]
    | |- FPr (abind HOLD _ _) => eapply FPr_bind_run; [reflexivity|]
    | |- FPr (abind (us _) _ _) => eapply FPr_bind_run; [reflexivity|]
    | |- FPr (abind (uc _) _ _) => eapply FPr_bind_run; [reflexivity|]
    | |- FPr (abind (ur _) _ _) => eapply FPr_bind_run; [reflexivity|]
    | |- FPr (abind (amodify RESTORE) _ _) => eapply FPr_bind_run; [reflexivity|]
    | |- FPr (abind _ _ _) => apply FPr_bind; [|]
    | |- FPr ((if ?b then _ else _) _) => destruct b
    | |- FPr (if ?b then _ else _) => destruct b
    | |- FPr (match match_copy ?wn ?st with _ => _ end) =>
        let ML := fresh "ML" in let ob := fresh "ob" in
        pose proof (match_copy_len wn (fst (fst (fst st))) (snd (fst (fst st))) (snd (fst st)) (snd st)) as ML;
        cbn [fst snd] in ML; destruct (match_copy wn st) as [[[ob ?] ?] ?];
        cbn [fst w_s w_c w_r wset_s wset_c wset_r] in ML; sacc_in ML; rewrite ?arr_len_set, ?arr_len_blit in ML;
        let LL := fresh "LL" in assert (LL : arr_len ob = NO) by (rewrite ML; assumption); clear ML
    | |- FPr ((match ?x with _ => _ end) _) => destruct x
    | |- FPr (match ?x with _ => _ end) => destruct x
    | |- FPr (amodify RESTORE _) => apply restore_fp; fp_state
    | |- FPr (amodify _ _) => apply fast_fp; [cbn [w_s wset_s wset_c wset_r]; sacc; first [assumption | reflexivity] | fp_state]
    | |- FPr _ =>
        first [ solve [eauto 3 with fp nocore]
              | progress (cbv beta zeta delta [aret aleave areturn aget agets gs gc gr us uc ur BITS HOLD DROPBITS INITBITS BYTEBITS
                                              set_mode set_msg go_bad set_adler_check CRC2 CRC4 aux set_back add_back set_lens
                                              PULLBYTE crc_input NEEDBITS DECODE1 DECODE2]) ]
    end.
  Ltac fp := repeat fp_step.

  Hint Extern 1 (FP _) => fp_state : fp.

  Lemma NEEDBITS_k_fp : forall k n w, FP w -> FPr (NEEDBITS_k k n w).
  Proof. induction k as [|k IH]; intros n w (F1 & F2 & F3 & F4 & F5); cbn [NEEDBITS_k]; fp. Qed.
  Lemma NEEDBITS_fp : forall n w, FP w -> FPr (NEEDBITS n w).
  Proof. intros n w HF. unfold NEEDBITS. apply NEEDBITS_k_fp. exact HF. Qed.
  Hint Resolve NEEDBITS_fp : fp.

  Lemma DECODE_k_fp : forall k p index need w, FP w -> FPr (DECODE_k k p index need w).
  Proof. induction k as [|k IH]; intros p index need w (F1 & F2 & F3 & F4 & F5); cbn [DECODE_k]; fp. Qed.
  Lemma DECODE1_fp : forall p n w, FP w -> FPr (DECODE1 p n w).
  Proof. intros p n w HF. unfold DECODE1. apply DECODE_k_fp. exact HF. Qed.
  Lemma DECODE2_fp : forall p l w, FP w -> FPr (DECODE2 p l w).
  Proof. intros p l w HF. unfold DECODE2. apply DECODE_k_fp. exact HF. Qed.
  Hint Resolve DECODE1_fp DECODE2_fp : fp.

  Lemma lens_repeat_fp : forall copy len w, FP w -> FPr (lens_repeat copy len w).
  Proof.
    intros copy len [s c r] (F1 & F2 & F3 & F4 & F5). unfold lens_repeat, us, FPr. cbn [w_s w_c w_r wset_s].
    lazymatch goal with |- context [loopZ ?n ?st ?a] => destruct (loopZ n st a) as [[l h] cp] end.
    unfold FP. cbn [w_s w_c w_r]. sacc. repeat split; assumption.
  Qed.
  Hint Resolve lens_repeat_fp : fp.

  Lemma arm_DONE_fp : forall w, FP w -> FPr (arm_DONE w).
  Proof. intros w (F1 & F2 & F3 & F4 & F5). unfold arm_DONE. fp. Qed.
  Hint Resolve arm_DONE_fp : fp.
  Lemma arm_LENGTH_fp : forall w, FP w -> FPr (arm_LENGTH w).
  Proof. intros w (F1 & F2 & F3 & F4 & F5). unfold arm_LENGTH. fp. Qed.
  Hint Resolve arm_LENGTH_fp : fp.
  Lemma arm_BAD_fp : forall w, FP w -> FPr (arm_BAD w).
  Proof. intros w (F1 & F2 & F3 & F4 & F5). unfold arm_BAD. fp. Qed.
  Hint Resolve arm_BAD_fp : fp.
  Lemma arm_LIT_fp : forall w, FP w -> FPr (arm_LIT w).
  Proof. intros w (F1 & F2 & F3 & F4 & F5). unfold arm_LIT. fp. Qed.
  Hint Resolve arm_LIT_fp : fp.
  Lemma arm_MATCH_fp : forall iv w, FP w -> FPr (arm_MATCH iv w).
  Proof. intros iv w (F1 & F2 & F3 & F4 & F5). unfold arm_MATCH. fp. Qed.
  Hint Resolve arm_MATCH_fp : fp.
  Lemma arm_DISTEXT_fp : forall iv w, FP w -> FPr (arm_DISTEXT iv w).
  Proof. intros iv w (F1 & F2 & F3 & F4 & F5). unfold arm_DISTEXT. fp. Qed.
  Hint Resolve arm_DISTEXT_fp : fp.
  Lemma arm_DIST_fp : forall iv w, FP w -> FPr (arm_DIST iv w).
  Proof. intros iv w (F1 & F2 & F3 & F4 & F5). unfold arm_DIST. fp. Qed.
  Hint Resolve arm_DIST_fp : fp.
  Lemma arm_LENEXT_fp : forall iv w, FP w -> FPr (arm_LENEXT iv w).
  Proof. intros iv w (F1 & F2 & F3 & F4 & F5). unfold arm_LENEXT. fp. Qed.
  Hint Resolve arm_LENEXT_fp : fp.
  Lemma arm_LEN_fp : forall iv w, is_mode (w_s w) = LEN -> FP w -> FPr (arm_LEN iv w).
  Proof. intros iv w E (F1 & F2 & F3 & F4 & F5). unfold arm_LEN. fp. Qed.
  Hint Resolve arm_LEN_fp : fp.
  Lemma arm_LEN__fp : forall iv w, FP w -> FPr (arm_LEN_ iv w).
  Proof. intros iv w (F1 & F2 & F3 & F4 & F5). unfold arm_LEN_, set_mode. eapply FPr_bind_run; [reflexivity|]. apply arm_LEN_fp; [reflexivity|fp_state]. Qed.
  Hint Resolve arm_LEN__fp : fp.
  Lemma codelens_body_fp : forall w, FP w -> FPr (codelens_body w).
  Proof. intros w (F1 & F2 & F3 & F4 & F5). unfold codelens_body. fp. Qed.
  Hint Resolve codelens_body_fp : fp.
  Lemma codelens_while_fp : forall k w, FP w -> FPr (codelens_while k w).
  Proof. induction k as [|k IH]; intros w (F1 & F2 & F3 & F4 & F5); cbn [codelens_while]; fp. Qed.
  Hint Resolve codelens_while_fp : fp.
  Lemma arm_CODELENS_fp : forall iv flush w, FP w -> FPr (arm_CODELENS iv flush w).
  Proof. intros iv flush w (F1 & F2 & F3 & F4 & F5). unfold arm_CODELENS. fp. Qed.
  Hint Resolve arm_CODELENS_fp : fp.
  Lemma lenlens_while1_fp : forall k w, FP w -> FPr (lenlens_while1 k w).
  Proof. induction k as [|k IH]; intros w (F1 & F2 & F3 & F4 & F5); cbn [lenlens_while1]; fp. Qed.
  Hint Resolve lenlens_while1_fp : fp.
  Lemma lenlens_while2_fp : forall k w, FP w -> FPr (lenlens_while2 k w).
  Proof. induction k as [|k IH]; intros w (F1 & F2 & F3 & F4 & F5); cbn [lenlens_while2]; fp. Qed.
  Hint Resolve lenlens_while2_fp : fp.
  Lemma arm_LENLENS_fp : forall iv flush w, FP w -> FPr (arm_LENLENS iv flush w).
  Proof. intros iv flush w (F1 & F2 & F3 & F4 & F5). unfold arm_LENLENS. fp. Qed.
  Hint Resolve arm_LENLENS_fp : fp.
  Lemma arm_TABLE_fp : forall iv flush w, FP w -> FPr (arm_TABLE iv flush w).
  Proof. intros iv flush w (F1 & F2 & F3 & F4 & F5). unfold arm_TABLE. fp. Qed.
  Hint Resolve arm_TABLE_fp : fp.
  Lemma arm_COPY_fp : forall w, FP w -> FPr (arm_COPY w).
  Proof. intros w (F1 & F2 & F3 & F4 & F5). unfold arm_COPY. fp. Qed.
  Hint Resolve arm_COPY_fp : fp.
  Lemma arm_COPY__fp : forall w, FP w -> FPr (arm_COPY_ w).
  Proof. intros w (F1 & F2 & F3 & F4 & F5). unfold arm_COPY_. fp. Qed.
  Hint Resolve arm_COPY__fp : fp.
  Lemma arm_STORED_fp : forall iv flush w, FP w -> FPr (arm_STORED iv flush w).
  Proof. intros iv flush w (F1 & F2 & F3 & F4 & F5). unfold arm_STORED. fp. Qed.
  Hint Resolve arm_STORED_fp : fp.
  Lemma arm_TYPEDO_fp : forall iv flush w, FP w -> FPr (arm_TYPEDO iv flush w).
  Proof. intros iv flush w (F1 & F2 & F3 & F4 & F5). unfold arm_TYPEDO. fp. Qed.
  Hint Resolve arm_TYPEDO_fp : fp.
  Lemma arm_TYPE_fp : forall iv flush w, FP w -> FPr (arm_TYPE iv flush w).
  Proof. intros iv flush w (F1 & F2 & F3 & F4 & F5). unfold arm_TYPE. fp. Qed.
  Hint Resolve arm_TYPE_fp : fp.
  Lemma arm_DICT_fp : forall iv flush w, FP w -> FPr (arm_DICT iv flush w).
  Proof. intros iv flush w (F1 & F2 & F3 & F4 & F5). unfold arm_DICT. fp. Qed.
  Hint Resolve arm_DICT_fp : fp.
  Lemma arm_DICTID_fp : forall iv flush w, FP w -> FPr (arm_DICTID iv flush w).
  Proof. intros iv flush w (F1 & F2 & F3 & F4 & F5). unfold arm_DICTID. fp. Qed.
  Hint Resolve arm_DICTID_fp : fp.
  Lemma arm_HCRC_fp : forall w, FP w -> FPr (arm_HCRC w).
  Proof. intros w (F1 & F2 & F3 & F4 & F5). unfold arm_HCRC. fp. Qed.
  Hint Resolve arm_HCRC_fp : fp.
  Lemma name_like_fp : forall fl w, FP w -> FPr (name_like fl w).
  Proof. intros fl w (F1 & F2 & F3 & F4 & F5). unfold name_like. fp. Qed.
  Hint Resolve name_like_fp : fp.
  Lemma arm_COMMENT_fp : forall w, FP w -> FPr (arm_COMMENT w).
  Proof. intros w (F1 & F2 & F3 & F4 & F5). unfold arm_COMMENT. fp. Qed.
  Hint Resolve arm_COMMENT_fp : fp.
  Lemma arm_NAME_fp : forall w, FP w -> FPr (arm_NAME w).
  Proof. intros w (F1 & F2 & F3 & F4 & F5). unfold arm_NAME. fp. Qed.
  Hint Resolve arm_NAME_fp : fp.
  Lemma arm_EXTRA_fp : forall w, FP w -> FPr (arm_EXTRA w).
  Proof. intros w (F1 & F2 & F3 & F4 & F5). unfold arm_EXTRA. fp. Qed.
  Hint Resolve arm_EXTRA_fp : fp.
  Lemma arm_EXLEN_fp : forall w, FP w -> FPr (arm_EXLEN w).
  Proof. intros w (F1 & F2 & F3 & F4 & F5). unfold arm_EXLEN. fp. Qed.
  Hint Resolve arm_EXLEN_fp : fp.
  Lemma arm_OS_fp : forall w, FP w -> FPr (arm_OS w).
  Proof. intros w (F1 & F2 & F3 & F4 & F5). unfold arm_OS. fp. Qed.
  Hint Resolve arm_OS_fp : fp.
  Lemma arm_TIME_fp : forall w, FP w -> FPr (arm_TIME w).
  Proof. intros w (F1 & F2 & F3 & F4 & F5). unfold arm_TIME. fp. Qed.
  Hint Resolve arm_TIME_fp : fp.
  Lemma arm_FLAGS_fp : forall w, FP w -> FPr (arm_FLAGS w).
  Proof. intros w (F1 & F2 & F3 & F4 & F5). unfold arm_FLAGS. fp. Qed.
  Hint Resolve arm_FLAGS_fp : fp.
  Lemma arm_HEAD_fp : forall iv w, FP w -> FPr (arm_HEAD iv w).
  Proof. ltac2:(KReplay.run1z (kr_t_RefInflateEqB ()) [] "#&Ygp%1p%2p%3p%4p%5p%6p'2g0000g001GS10g002XS11f0O1g003nS12g004IS13g004cS14g005AS15Q!s1$6OS16g007eS17f1O1O1O2p,2NOO3S18Q12Q13!sQ%95S19Q!sL'p,2T0O3!sG/:NS1:g00;aS1;!sL+O!sL%g00=1S1<!sT+=JS1=g00>^S1>!sT%S1?g00?nS1@O3O1Q!sT'Q!s>$A>S1AO3O1O2O2O2S1Bg00BOS1Cg00CfS1Dg00DFS1Ef3f!sI$f0!sf'5!s+$6Q17f3!uZ2F!u9+Q!uU%4!uU7Q1:Q1;!sB+!uK&!tp-=Q1>!sE%S1GQ!u74GQ!u21H!tD35!tD-S1I!tG35!tGA!sE$S1J!tG5J!tG-S1KQ1CQ1DQ1Ef7f6!vB1!tU$7!tU0L!tU38!tUA!sE$S1M!tU5M!tU0N!s~39!s~-S1O!t%6!sH$S1P!t%5P!t%+S1Q!uV,;f:!uV1!t7$;!t70R!t76<!t7%S!t75S!t7-T!s`6=!s`%U!s`&S1V!sH-U!sc&S1W!tr,?f>!tr'!sq1?O1O1!sn+X!sE3@!sE%!sw&Yg00EZS1Zg00G:S1[Q!{q$HVQ1[Q1[f0i201spB0120O2S1\Q1[g00IeS1]g00JES1^Q1DO1g00KTS1_g00L1S1`!#3M%MES1aO2g00McS1bg00O7S1c!sB$PJS1d!uD$Dg00Q\S1eg00S0S1fg00SNS1gQ!s%'g00T3S1h!vE%iO1S1jO1S1kO1S1lO1S1m!sp$d!u_$Dg00TXS1n!s4$]Q!tr,UhS1og00VFS1pQ!t}$VdS1qQ1`f2O1Q1f!t>$!t6&rO2Q1aO!s?$_f0Q!tg$WBS1sQ!s%0!tv+!s5+sQ1jO1!s$;S1tO2S1uO2Q!ux'!tu-!te%WgS1v!tb%!v_%Y<S1w!wE%ZKS1x!t^$!tS-h!t&'yO1S1zO2!w|%S1{O1S1|g00[bS1}!v<%]3S1~O2S20n010!s#$20000!vc'!ta%!t=&]SS21f0g00^jS22!t$+23O1S24!sZ/g00`BS25!u/%!s>0aRS26!s4$bg00bfS27O1pB0000S28O4!s1'9!s1'!s9,:O4!xI/d8S2;!us$jO1S2<O1S2=!xY4eHS2>Q1_Q!xL%3!xL&hO1!xD&Q!xp'eeS2?g00fES2@g00gRS2Ag00goS2Bf0Q2<O2S2Cg00i;S2Df1!s8$O!yF'sQ!w9$2EO1S2F!yI+S2G!w~$i[S2Hg00jmS2IO1!u?+Q!u:&iO1S2JO1S2K!u:1!tn%!w>$lNS2L!s{%MQ!st$m_S2N!st&!w#&oDS2OQ!sq%P!{t/Q!t$&!z%8Q1vf6!y|&!x`%Q!yr$2A!u^+!~]&1S2QQ!yG;[!s/$\!s/$!t,,2>g010XS2RQ1zQ2Af2!vk&SO2Q2RQ1vf0O1Q2SO2O2S2T!uR$115S2U!uR012SS2VfK!zN$13bS2Wf0Q2B!x@'Q2Af3!w\'!z]+XO2Q!{66158S2Yf0!ui$!sR'ZO1S2[!zq116OS2\g017jS2]!{7,!{X%n!vr1b!un$4!w{%Q1q!}U&g!s%1k!~e02^!yD+g019DS2_g01:WS2`!w+1!tJ%26!|#'i214hold!u4$1S2a!|:,b!s1,c!s1,dO4!sx01!xB&!sG+eO4i222b4!s?$2!}:,!s]62!s<3i232b8!sB$3!sB01!sX&1!sv@0S2ffAQ1>fAO1fAg01;hS2gg01<BS2hQ1[!v>$=US2i!yw$!sO&O3O2S2j!w6$`!s<&!{0&S2k!wV$]!#;w&!zR+f0!wr$c!yv-Q!#930Q!#9-2Q1o!xE+!t8&E!x-%lQ!#8r/!#7w<Q1v!s]+!|y&|!|Z5!#5?/Q!#5&2Q!#4},Q1>fF!tR%m!#5,22GO2Q2HQ!#3t1!#3d22M!sK$!#3K-Q!#3>PQ1>fI!uH,!~|UT!tP$!~I/Q2VfLQ!}p$!zrCO!ziX!zcWfCO1O2f0g01>hS2n!#B-&!#J8,B!~0$!#J8'2o!#Hr2!sG$!#GC&2p!#FC2!sE'O!sE$q!#DP0cQ1@O3S2rO1S2s!s?1AO3S2tO1S2uO2S2vO2S2wO2f>Q2nQ2pQ2wf:!s1$qQ2vf6!s1$sQ2uQ2rg01?CS2x!sq$!#4Y4g!#@Z+2!{U&y!s,%z!#4s0{!sg$4p-0!vA$?_S2|g01@<S2}!s;$Q2|Q!s1,g01@aS2~Q2|i241pn011240003!w:$!w?&S30Q2|!sB/124!s'$00!s`$51z!sD$5000300!sF,i261e!x?$6g01A=S3!#C]'!#C1'sQ!u;'S32O1S33!s2%4f0O6!tr%AYQ2|f0O2S35i271HpB2127i282XX!t,$8Q2seQ2tQ!va%!u~0Q2|Q!u8,!tr4!tm%Q!th&sQ!tN'6!tN&Q35!t=%!t7'ueO4!s$%Q12Q!yu%!y\%!yC3=g01B8S37Q1>fBO1Q1cO2S38O1S39!#K_339!#Pk/O2S3:eQ3:e!z_-!{M,g01CNS3;fBQ38O2S3<O1S3=!{`-!{]03=!#Rk:Q3<O!#Ot>!sF&S3>!u$5>!u$2eQ11!sV$e!#8:%2iQ1DQ1~Q3<O3O2S3?eQ3?!sD'1bQ1cfB!ub%@eQ3@eg01DaS3AQ!#8\ZD!t{%B!#8\Q!s]$!#8\d2l!#8P~!#8PCHO!#8P?2e!#7O|S3CfBg01F=Q1lfBQ2n!|%A!{y&O1S3D!#S$&3E!yr-D!#Rw&3FO2S3GO2S3HO2S3I!#6O'3H!#6O'3G!#6O$3EQ3Ff2f1!}Z'S3J!}]&3IO2S3KeQ!s&'11fBO1eS3LO3!zP'e!u4$!{2&DQ10Q!#_m$!u4$8Q1B!sO'!zQNG!u]%M!zQRG!x;+S3N!#@2e!y3&!z]~!z]CK!uH-O!#@2kN!#@2~!#@2>f2O5!#[<$FQ!#a@%IQ!#`&+!y8N!v7&!y5G3O!xyfL!xy~!xyIO!xy-P!xylR!xy~!xyA6!xy'LQ!#dE%OQ!#cM+!xyNO!xyNP!xyfP!xy~!xyIS!xy-Q!xylV!xy~!xyA:!xy'RQ!#h-%VQ!#gT+!xyNS!xyNQ!xyfT!xy~!xyIW!xy-R!xylZ!xy~!xyA>!xy'XQ1YQ1Z!xjMV!#>r$S!#>rQV!v_-T!y%7S3U!y+RW!y+6S3V!y/~!y/6ZO!#FW?!y+W]!y+YS3W!y/9S3XO4S3Y!y5MS3ZfAg01G\S3[Q1;!#^r$S3\fAQ2gQ2hQ14O1Q2iQ14Q3\!#_K%3]!yE6U!#314_Q3\Q1t!#Ms$^!v/$!#_h8!#3U6R!#3U7!w,&!v`%4!s515Q!u:%!#WE$3_O1Q!#mU4!z6OX!#4<6!um%2?Q2@Q2AQ2CQ2D!tG&!#O_%`!#m#+!#lo,!zi~!zi3[!ziu^!#4oZS3a!#4r8S3b!zfG!#_T&Q!#T?'3UQ!xtB`!xh8S3cfBQ3T!zF>!z/5!xB$2f0Q!#`v7CO!#`v/3dQ!#`v1!sG$!#`v&3e!#XF1!sE+O!sE$f!#QV5!sH$S3g!#QV'h!#QV,g!#QV'iO2S3jO2S3kO2S3lf?Q2nQ3eQ3kf;!s1$fQ3jf7!s1$hQ3if3f2!#QV+mQ12Q!u4%!ts%!tZ6x!t]&Q1zO2S3nO1S3o!#Z-4o!#\03peQ3p!#\08Q3;fCQ3nO2S3qO1S3r!#\';r!#\'<qO!#\'@!sF$S3s!t{5s!#\'7q!#\'6q!#5P$teQ3t!#\''wQ1{fC!u]%ueQ!s&$!vj'3lO2S3veQ!s&'1!{2$!t$3fC!t#%weQ3weS3x!t&'}!sF1yeQ3yei291bn01129!#7o+2129!s\&3UfBO1!#V8F!#6@?!#V,%z!|V0!#PzD!sz@K!sz%{!sz1!#K{C!sz@O!sz%|!sz1!#F|C!sz@S!sz%}!sz1!#A}4!sk@!#Ar%~!sk0S40fA!yc$;fAQ23Q!#tR&O2S41!#<^&D!#<^%D!sP,1!sP&Q22O2S4!s'$3O3O2!#5k+!tH+U!tH$44O1S45Q29Q43!#4j8A!#4j046!#4j2A!#4j-47!#4j2A!#4j-48!#4j5!#?2$4!#h5&S4:!sH,4!#h8&S4;O2S4<O2S4=O2f=Q2nQ47Q4=f9!s1$8Q4<f5!s1$:Q4;f1f0!#4g'4>Q12Q!u1%!tp%!tW521Q42g01I0S4?g01JGS4@Q4!#|S$K\S4AQ14g01L<S4BQ44O1Q!s9$Q4BQ2DQ44!#=d$1g01MHQ14O1O3O3S4!~U$O1S4D!#3^34D!#5[24EeQ4E!#5[;!wk$1Q1>Q4!v1$FQ4?Q4@Q4FO1Q!t8&2S4GO1S4H!#5y:4H!#5y;4G!#5y@!sF%S4I!uA5I!#5y64G!#5y54GO3O2S4JeQ4J!sD+5Q44Q43!u7%KeQ4K!#4JJ6Q28!#3zJ!sR$!#3RI!sR$!#3&I!sR$!~Z1!}%,!sC$AQ!zC5!wA'g01MhS4Lg01O?S4M!|E&!#Dv%aO2S4N!w],4!$--%S4OeQ4O!#q&;PVS4PfAQ4NO2S4QO1S4R!y&<R!y&=Q!y&B!sF$S4!$?e44S!y&8Q!y&7Q!y&%TeQ4T!sD+6!~y$2S4UeQ4UeS4VQ!y%@bQ27!$Gn+!xx8!sI$!$Du'!xo8!sI$!$Bh'!xf8!sI$!$A?'!x]$2n!#3f>27!#|{$4WO1S4X!s?1AO3S4YO1S4ZO2S4[O2S4\!#59-\!#59+[!#59%XQ4ZQ4WQ!#|v+s!#|j/!s/%!#|i$O1S4]O!#|i+4^!sZ$4!#|T4~!s4$|!#|J94_!#z8AS4`Q31Q!#{V'Q35i2:3H19pB212:!sL$8Q4XeQ4Y!u1&!t[<30!t[5!#}c/!tXAa!tX$!#{`2!tQ+Z!#{`/!#8h@!#{[$AO1Q27O2S4bO1S4c!{U5c!#7t3deQ4d!#FQ<AQ4bO2S4eO1S4f!}R<f!}R=e!}RB!sF$S4g!t{5g!}R8e!}R7e!}R%heQ4he!{i0A!u]%ieQ4iei2;3H1!$76$;i2<3H1!$#o$<f1f0O2n2!ya+12!s/&!sF%i2=3H16!s3$=!sSB=i2>3H15!s3$>!sSB>i2?3H1!y'%?!sSB?i2@3w'!$=2$@i2A2a!s2%A!#3|1!uw-!v]$pB1000i2B2w'pB112Bi2C1a!s1$CeO7!#8|8AO5O2ei2D3H13!t6$Di2E3H1!tC%E!t|BEi2F3H1!#Rl$F!sSBFi2G3H1!s3%G!sSBGi2H2H9!s2$H!sRBHi2I3w'!tT%Ii2J2a!s2%J!vR8!ux11O5!v['!vU%!vP<!#Ex%!sW$eO9!su44Q40!vo+K2H!zC%Ki2L2H!zB%L!u?BLi2M2H!zA%M!sRBMi2N2H!z@%N!sRBNi2O2H!z?%O!sRBOi2P3w'!s3%Pi2Q2a!s2%Q!vkA!#Jz9!$=?$4j!#Kg0!w;M3UQ3cfB!vt$!#g7+!#^J63V!#^+>!#WA$4k!#^+B!#bn8S4lfBg01QiS4m!sx&!$&k$4n!$IL$4ofB!#bc44ofBO3O2!#`:+3S!#gA24p!u-4BQ4o!s}$Q2DQ!t0+q!u,5S4r!#[g<!uI+!#]Q1!#[l'!$2T+0!#6g'g01S:S4sf0g01TMS4tQ17!$Ko$I!vW$3i2R1w!v5$RS4u!se2Q3;f0!#:J%0O1g01UcS4v!s`%!s[%!#Pm&wfC!#V~%!#:51!tA%C!tA&S4x!#:2;x!#:2+3k!#8T$yeQ4y!#;394sfCQ4xO2S4zO1S4{!t#<{!#;3<z!#;3A!sF$S4|!#;34|!#;37z!#;36z!#;3$}eQ4}!#KH@!w?/2!w?&2O1Q!w:'O2S4~!#E_:!sc/6!sc&6!sc150!#Ey:!sc/:!sc&:!sc21!#F;:!sc/>!sc&>!sc2!#FUJ4v!#FU$53O1S54!s?1AO3S55O1S56O2S57O2S58O2S59!#FX'58!#FX'57!#FX$54Q56Q53!#FX232!#F<%5:Q!#E=-S5;!#Cf,H!{O$8Q54eQ55!sj&5:Q!#D=-S5<!sX76!#D@W4vO2S5=O1S5!$>s45!$>s2S5?eQ5?!#D@>5=O2S5@O1S5A!|3;5A!|3<5@!|3A!sF%S5B!t{5B!t{4C!|6$!t[%D!|945@!yC%EeQ5E!$Fy$K!#<ZH!#<TH!#<NH!#<HH!#<A$!#<;<!{{/1!xM&1!{{0!#;y4S5FeS5G!#@<5uQ4wfC!#<#%!t-%HQ2I!#g$%5HeQ5H!#<A-KQ3XfCQ4mQ4kQ2JO2S5IfC!#:r45I!#fd$!#:T%5IQ!$`,%5J!#:&@NO1Q!#pn2fE!#:&=Q4sf0Q!#9x,NO!#9>,S5KQ4wfD!#ag8DO!#ag/5!$qI-9!sG+!#ag&5M!{%2!sE+O!sE$N!{'5!#v>%5O!#ag&5P!{,-O!#ag&5QO2S5RO2S5SO2f@Q2nQ5MQ5Sf<!s1$NQ5Rf8!s1$PQ5Qf4f3!#ag'5T!}Y6!v,%D!v,&S5U!}V<U!}V,5!$bC$5VeQ5V!#;d<DQ5UO2S5WO1S5X!t#<X!~W=W!~WB!sF$S5Y!~W5Y!#;d65W!#;d55W!~Q%ZeQ!s&$!{c6!y1&!{c3NfD!u~%[eQ5[e!#^\,PQ3WfDQ!w8%!yC%!y&24LQ!#^R$!wA$DQ3`!|3$O2g01W3g01X@g01X]!yS+!sE%1O2S5\!v2,5R!#5-&]eQ5]!wR;PfDQ5\O2S5^O1S5_!wR<_!wR=^!wRB!sF$S5`!wR5`!wR8^!wR7^!wR%aeQ5a!sD+OQ2J!w1'beQ5b!$IRI!#~lE]O!#~ls`!#~lP!$E\I!uBFa!uBud!uBR!$A}H!uBFe!uBuh!uBR!$>FH!uBFi!uBul!uBR!$:g9!u3Fl!u3uo!u3QS5cfAQ4mQ3\!#?-%d!$6_65d!$6_$!#>9,!uE6k!uE+S5e!$wJ0Q4mQ4n!t1$!#S$$5f!$wV+!$<w45g!usB>Q!$wQ&Q5I!sx&hO!$wR-5hO2!#V&%!vB3nQ1[Q!$w@4!u}$`!tr/iO!$yL+!vrES5jfAQ5e!#B8<!v1-5i!uv>!$3a+!$Z>&!$[r>xQ!$dp%5fO2S5kO1S5l!#8w4l!#H|3meQ5m!#Jy<BQ5kO2S5nO1S5o!#:t;o!#:t<n!#:tA!sF$S5p!t{5p!#:t7n!#:t6n!#:t$qeQ5q!$/f-!w/'h!w/'!$d{%5reQ5reQ3L!sq2!#[E$S5seQ5s!sp+}!sC1teQ5te!$/O=5g!#t2$!#<5D!{AE4mQ4j!zO/u!{I1u!{I<q!{I>z!sx,!{FH!#<3D!u@H!#_p$J!#BM'!uI&v!uI1v!uI<u!uI>{!uIS!#<:C!uINN!uI3w!uI1w!uI<y!uI>|!uIS!#<AC!uINR!uI3x!uI1x!uI<}!uI>}!uIS!#<H4!|BI4!u1/y!u11y!u1;p+01A!u4>~!u4/S5!%9o+5{O2S5|!u=<S5}!%+d,Q2j!w:9T!w:3~!u/'Q!%+a'5~!tK$60!#9Z<!uP:B!uP>!tM$W!tM1!wgB!$F{4!#Ub>UO!#Ub-61Q4wfB!#:{%!#9q1!s\%B!s\&S62!#9n:62!#gw,H!v5%3eQ63!#S9<BQ6!sM$4O1S65!t#<5!#:o;6!%LJ@!sF&S66!#:o366!#:o664!#:o564O3O2S67eQ67!#9<:!#gN6!#f}6!#fT6!#f'3!#e6I!#df/!$%N&!#df%!#dP/!sB+!#dP,!#cN&5CeQ5DeQ!#a;-;!s+$!#~3C!s+$!#~+C!s+$!#}}C!s+$!#}vC!s+$@!s+$AQ5F!#uI5!{2&!#Wc2U!#?R%68eQ68!#Wc,5|Q2dfBg01Z1S69p+01AO1!#D`=!#qe22WQ!#qe$!}~;X!}~5!}2,!sv/f0!}H,:!#EV1!#s|'!$N>E!t`%CO1Q5zO2S6;O1S6<!{h5<!#EV26=eQ6=!$N>>6;O2S6>O1S6?!}e<?!}e=>!}eB!sF$S6@!t{5@!}e8>!}e7>!}e%AeQ6AeQ3x!#DJ=!#:Q,!xj-!xQ=5z!x'0!wm4!$Mh&!t`%!#:`%5{!#F&%6BeQ6B!$@cJ[Q2c!$@cJ!sR$!$@cI!sR$!$@cI!sR$!$L?:!sC$!$Kl,ZQ!$Kl,6C!$Kl=Y!#q2&1aO2S6DO2S6E!#R,02\Q2]O1Q2bQ6E!#:s8!wb%1!}5+]!#:s0F!sV3!#}-%[DS6G!#;P'!s[0!#PE%6HQ6EQ!$JPI6D!sk%1S6!$G:46!$G:2S6JeQ6J!$IU<6E!$IU%6E!tm+S6KO1S6L!}$<L!}$=K!}$B!$Sr$6!%^<46M!}$8K!}$7K!{E%NeQ6N!#|`I4sf2Q!wN%2!wN-!{S=!s`/6!s`&6!s`4!#|Z?4sf:!s`&:!s`4!#|W?4sf>!s`&>!s`4!{}$!yD%!xA2!sX%A!sX&S6O!x0<O!x0,4=!xb%PeQ6P!#Ar<AQ6OO2S6QO1S6!$IL;6!$IL<6!$ILA!sF%S6!$IL46!$IL76!$IL66!$IL$6TeQ6Tei2S3H2!|{%Si2T3H2!#FR$T!#>7ATi2U3H2!#I6$U!sSBUi2V3H2!s3%V!sSBV!s+$:!sLB:i2W3w'!u0%Wi2X2a!s2%X!{T2!yM41!xs&1!yM0!$6|G6FQ6HQ6E!#@Z/\Q2]Q6E!y9%UeQ6U!%7aL2a!%1{L2a!%+TL2a!%#,L2a!$y^=2afAQ3\fAQ3]!#8B,!%X02Q3\Q!%Wh,S6VQ2_Q!%Wa2S6WO1S6!wh$!%Wg&fA!$/5A6W!#z0&6Y!s<1!#z0$6ZO2S6[O2S6!$N^-6!$N^+6!$N^%6YQ6ZQ6V!#Dy&!|k+]Q14f0!u$9]!tL&f!%lo&2_!$0m$6^!$ON6sQ!$O<$S6_O!$0%$6`Q!$N@6Y3H24pB212Y!zu$8Q1<Q6!#tB$!t6%!#tw$S6a!t61sQ!t%,b!t%6!sz4aO1!#_s8!v$56]!vt&!ud0AO3S6c!tT&6`Q!$O,9!tB/c!u>1!sh$d!sh'b!uD$!$RH5!s-&4_!$PsA!$Q7Z!u,Dd!vI:!$43V6WO2S6eO1S6f!#7V4f!#?l3geQ6g!$43>6eO2S6hO1S6i!#9S;i!#9S<h!#9SA!%oO$6j!t{5j!#9S7h!#9S6h!#9S$keQ6k!#gF'bQ6W!$QM%6leQ6l!#?xA6f2!#Ms%!#?^86f6!sF'!#?D76f:!sF'!#?&76f>!sF'!#>h$Vi2Z3H2!$Kh$Zi2[3H!%Sv%[!#9}A[i2\3H2!$Kj$\!sSB\i2]3H2!$Kk$]!sSB]!s+$Y!sLBYi2^3w'!{G%^i2_2a!s2%_!w%2!up'!$2e$!#;3G!#7N1O!$ON3!#8s-!sD$!tH$S!s+$!#>~C!s+$!#>wC!s+$!#>pi!s+$W!s+$!#>c7!uI2!$NSL!#M0-CO!$Rm9!#NZ$!vE,!#Zp81!#ZpG1!#ZpG1!#ZpG1!#Zp?!vE:!uI-!vEM!#Zw%!uy$!#6d%1!#UXA!#f&;@!#f&6!#i/$!u0$!#ei9!#s}$!wd0!#jM&5}!wd/D!s+$E!vJBE!s+$F!sLBF!s+$G!sLBG!s+$H!sLB!$G@$I!s+$!$Zm;!#o+H_!#jg,6m!#lp/6mO!#n{:p!w?8uO!#nkG!yBNgQ5j!#3z;2KQ5!|[0!$Fb8!v[3!$Fb8!sL3!$Fb8!sL3!$Fb8!sL3!$FbC1!$1>M\O!$/1s_!$1>Q!#5jM!$?%$!~KN5J!tq$!%;EaY!vCu\!%;E[6n!#rq6!{793X!$Kd%!vLI4r!tz$!%?8K!tY3!tz'S6o!tr2B!tr;=Q4l!#7eO3^!wrAU!wr,!%CuT4kO!%CiV!$b=5CQ!$b&6!v}+!v?3!vX$!%@94A!vU:1nQ3Z!$i~'`2H!#WM$`i2a2H!#62$a!#3LAai2b2H!tG%b!sRBbi2c2H!s2%c!sRBc!s+$7!sLB!#G/$B!s+$!uQ%!#An=1!%Pf;2m!%PZQF!y4A!%PTJ3M!%I;2!%PH~!%PH3J!#4>tM!%VN~!%VN?!#8ML1mQ3C!#33O2k!&0[fC!w5%!z#PC!z#jB!z#~!z#<3N!ynlJ!&0;~!&0;W!#H}=2f!#6R%!sB'EfB!#Vb$ei2d2F!#Sk$di2e2F!u#%e!#5>1!#P-27i2f2F!#7D$f!sREg2F!#7d$g!sREh2F!ua%h!sRC!s+$Ri2i2iv!s2$io").
Qed.
  Hint Resolve arm_HEAD_fp : fp.
End Frame.

Section FrameB.
  Variable NO : Z.
Variable TOT0 : Z.

  Definition cmodes (m : Z) : Prop := m = CHECK \/ m = LENGTH \/ m = DONE \/ m = BAD.
  Definition FPB (w : iw) : Prop :=
    arr_len (ic_outbuf (w_c w)) = NO /\ ic_total_out (w_c w) = wrap64 (TOT0 + ir_put (w_r w)) /\ ir_out (w_r w) = ir_left (w_r w)
    /\ is_mode (w_s w) <> MEM /\ is_mode (w_s w) <> SYNC /\ cmodes (is_mode (w_s w)).
  Definition FPBr {A} (res : ares A) : Prop :=
    match res with ARun _ w => FPB w | ALeave w => FPB w | ARet rc w => FPB w /\ RETOK rc w end.

  Section Rules.
    Context {A B : Type}.
    Lemma FPBr_bind : forall (m : AM A) (f : A -> AM B) w,
      FPBr (m w) -> (forall a w', FPB w' -> FPBr (f a w')) -> FPBr (abind m f w).
    Proof. intros m f w Hm Hf. unfold abind. destruct (m w) as [a w'|w'|rc w']; [exact (Hf a w' Hm) | exact Hm | exact Hm]. Qed.
    Lemma FPBr_bind_run : forall (m : AM A) (f : A -> AM B) w a w',
      m w = ARun a w' -> FPBr (f a w') -> FPBr (abind m f w).
    Proof. intros m f w a w' E H. unfold abind. rewrite E. exact H. Qed.
  End Rules.

  Ltac fpb_state :=
    first [ assumption
          | unfold FPB; cbn [w_s w_c w_r wset_s wset_c wset_r RESTORE]; unfold fixedtables; sacc; rewrite ?arr_len_set, ?arr_len_blit;
            repeat match goal with |- _ /\ _ => split end;
            first [ assumption | reflexivity | (intros XX; cbv in XX; discriminate XX)
                  | match goal with H : is_mode ?s = _ |- is_mode ?s <> _ => rewrite H; intros XX; cbv in XX; discriminate XX end
                  | match goal with |- (if ?b then _ else _) <> _ => destruct b; intros XX; cbv in XX; discriminate XX end
                  | (unfold cmodes; first [left; reflexivity | right; left; reflexivity | right; right; left; reflexivity | right; right; right; reflexivity]) ] ].
  Create HintDb fpb discriminated.
  Ltac fpb_step :=
    cbv beta zeta;
    lazymatch goal with
    | |- forall a w, FPB w -> _ => intros ? ? (?&?&?&?&?&?)
    | |- FPBr (ARun _ _) => unfold FPBr; fpb_state
    | |- FPBr (ALeave _) => unfold FPBr; fpb_state
    | |- FPBr (abind (gs _) _ _) => eapply FPBr_bind_run; [reflexivity|]
    | |- FPBr (abind (gr _) _ _) => eapply FPBr_bind_run; [reflexivity|]
    | |- FPBr (abind (gc _) _ _) => eapply FPBr_bind_run; [reflexivity|]
    | |- FPBr (abind aget _ _) => eapply FPBr_bind_run; [reflexivity|]
    | |- FPBr (abind (BITS _) _ _) => eapply FPBr_bind_run; [reflexivity|]
    | |- FPBr (abind HOLD _ _) => eapply FPBr_bind_run; [reflexivity|]
    | |- FPBr (abind (us _) _ _) => eapply FPBr_bind_run; [reflexivity|]
    | |- FPBr (abind (uc _) _ _) => eapply FPBr_bind_run; [reflexivity|]
    | |- FPBr (abind (ur _) _ _) => eapply FPBr_bind_run; [reflexivity|]
    | |- FPBr (abind _ _ _) => apply FPBr_bind; [|]
    | |- FPBr ((if ?b then _ else _) _) => destruct b
    | |- FPBr (if ?b then _ else _) => destruct b
    | |- FPBr ((match ?x with _ => _ end) _) => destruct x
    | |- FPBr (match ?x with _ => _ end) => destruct x
    | |- FPBr _ =>
        first [ solve [eauto 3 with fpb nocore]
              | progress (cbv beta zeta delta [aret aleave areturn aget agets gs gc gr us uc ur BITS HOLD DROPBITS INITBITS BYTEBITS
                                              set_mode set_msg go_bad set_adler_check CRC2 CRC4 aux set_back add_back set_lens
                                              PULLBYTE crc_input NEEDBITS DECODE1 DECODE2]) ]
    end.
  Ltac fpb := repeat fpb_step.
  Hint Extern 1 (FPB _) => fpb_state : fpb.

  Lemma NEEDBITS_k_fpb : forall k n w, FPB w -> FPBr (NEEDBITS_k k n w).
  Proof. induction k as [|k IH]; intros n w (F1 & F2 & F3 & F4 & F5 & F6); cbn [NEEDBITS_k]; fpb. Qed.
  Lemma NEEDBITS_fpb : forall n w, FPB w -> FPBr (NEEDBITS n w).
  Proof. intros n w HF. unfold NEEDBITS. apply NEEDBITS_k_fpb. exact HF. Qed.
  Hint Resolve NEEDBITS_fpb : fpb.
  Lemma arm_DONE_fpb : forall w, FPB w -> FPBr (arm_DONE w).
  Proof. intros w (F1 & F2 & F3 & F4 & F5 & F6). unfold arm_DONE. fpb. Qed.
  Hint Resolve arm_DONE_fpb : fpb.
  Lemma arm_LENGTH_fpb : forall w, FPB w -> FPBr (arm_LENGTH w).
  Proof. intros w (F1 & F2 & F3 & F4 & F5 & F6). unfold arm_LENGTH. fpb. Qed.
  Hint Resolve arm_LENGTH_fpb : fpb.
  Lemma arm_BAD_fpb : forall w, FPB w -> FPBr (arm_BAD w).
  Proof. intros w (F1 & F2 & F3 & F4 & F5 & F6). unfold arm_BAD. fpb. Qed.
  Hint Resolve arm_BAD_fpb : fpb.
End FrameB.

Ltac fpb_state :=
  first [ assumption
        | unfold FPB; cbn [w_s w_c w_r wset_s wset_c wset_r RESTORE]; unfold fixedtables; sacc; rewrite ?arr_len_set, ?arr_len_blit;
          repeat match goal with |- _ /\ _ => split end;
          first [ assumption | reflexivity | (intros XX; cbv in XX; discriminate XX)
                | match goal with H : is_mode ?s = _ |- is_mode ?s <> _ => rewrite H; intros XX; cbv in XX; discriminate XX end
                | match goal with |- (if ?b then _ else _) <> _ => destruct b; intros XX; cbv in XX; discriminate XX end
                | (unfold cmodes; first [left; reflexivity | right; left; reflexivity | right; right; left; reflexivity | right; right; right; reflexivity]) ] ].
Local Hint Extern 1 (FPB _ _ _) => fpb_state : fpb.
Local Hint Resolve NEEDBITS_fpb arm_DONE_fpb arm_LENGTH_fpb arm_BAD_fpb : fpb.
Ltac fpb_step :=
  cbv beta zeta;
  lazymatch goal with
  | |- forall a w, FPB _ _ w -> _ => intros ? ? (?&?&?&?&?&?)
  | |- FPBr _ _ (ARun _ _) => unfold FPBr; fpb_state
  | |- FPBr _ _ (ALeave _) => unfold FPBr; fpb_state
  | |- FPBr _ _ (abind (gs _) _ _) => eapply FPBr_bind_run; [reflexivity|]
  | |- FPBr _ _ (abind (gr _) _ _) => eapply FPBr_bind_run; [reflexivity|]
  | |- FPBr _ _ (abind (gc _) _ _) => eapply FPBr_bind_run; [reflexivity|]
  | |- FPBr _ _ (abind aget _ _) => eapply FPBr_bind_run; [reflexivity|]
  | |- FPBr _ _ (abind (BITS _) _ _) => eapply FPBr_bind_run; [reflexivity|]
  | |- FPBr _ _ (abind HOLD _ _) => eapply FPBr_bind_run; [reflexivity|]
  | |- FPBr _ _ (abind (us _) _ _) => eapply FPBr_bind_run; [reflexivity|]
  | |- FPBr _ _ (abind (uc _) _ _) => eapply FPBr_bind_run; [reflexivity|]
  | |- FPBr _ _ (abind (ur _) _ _) => eapply FPBr_bind_run; [reflexivity|]
  | |- FPBr _ _ (abind _ _ _) => apply FPBr_bind; [|]
  | |- FPBr _ _ ((if ?b then _ else _) _) => destruct b
  | |- FPBr _ _ (if ?b then _ else _) => destruct b
  | |- FPBr _ _ ((match ?x with _ => _ end) _) => destruct x
  | |- FPBr _ _ (match ?x with _ => _ end) => destruct x
  | |- FPBr _ _ _ =>
      first [ solve [eauto 3 with fpb nocore]
            | progress (cbv beta zeta delta [aret aleave areturn aget agets gs gc gr us uc ur BITS HOLD DROPBITS INITBITS BYTEBITS
                                            set_mode set_msg go_bad set_adler_check CRC2 CRC4 aux set_back add_back set_lens
                                            PULLBYTE crc_input NEEDBITS DECODE1 DECODE2]) ]
  end.
Ltac fpb := repeat fpb_step.

Section BK.
  Variable NO : Z.
Variable TOT0 : Z.

  Definition caseA (w : iw) : Prop := ic_total_out (w_c w) = TOT0 /\ ir_out (w_r w) = NO.
  Definition caseB (w : iw) : Prop :=
    ic_total_out (w_c w) = wrap64 (TOT0 + ir_put (w_r w)) /\ ir_out (w_r w) = ir_left (w_r w) /\ cmodes (is_mode (w_s w)).
  Definition BK (w : iw) : Prop :=
    arr_len (ic_outbuf (w_c w)) = NO /\ is_mode (w_s w) <> MEM /\ is_mode (w_s w) <> SYNC /\ (caseA w \/ caseB w).
  Definition BKr {A} (res : ares A) : Prop :=
    match res with ARun _ w => BK w | ALeave w => BK w | ARet rc w => BK w /\ RETOK rc w end.

  Lemma FP_BK : forall w, FP NO TOT0 NO w -> BK w.
  Proof. intros w (F1 & F2 & F3 & F4 & F5). split; [exact F1|]. split; [exact F4|]. split; [exact F5|]. left. exact (conj F2 F3). Qed.
  Lemma FPr_BKr : forall {A} (res : ares A), FPr NO TOT0 NO res -> BKr res.
  Proof. intros A [a w|w|rc w]; cbn [FPr BKr]; [apply FP_BK | apply FP_BK | intros [H1 H2]; split; [apply FP_BK; exact H1 | exact H2]]. Qed.

  Lemma FPB_BK : forall w, FPB NO TOT0 w -> BK w.
  Proof. intros w (F1 & F2 & F3 & F4 & F5 & F6). split; [exact F1|]. split; [exact F4|]. split; [exact F5|]. right. exact (conj F2 (conj F3 F6)). Qed.
  Lemma FPBr_BKr : forall {A} (res : ares A), FPBr NO TOT0 res -> BKr res.
  Proof. intros A [a w|w|rc w]; cbn [FPBr BKr]; [apply FPB_BK | apply FPB_BK | intros [H1 H2]; split; [apply FPB_BK; exact H1 | exact H2]]. Qed.
  Lemma BK_FPA : forall w, BK w -> caseA w -> FP NO TOT0 NO w.
  Proof. intros w (B1 & B2 & B3 & _) [A1 A2]. exact (conj B1 (conj A1 (conj A2 (conj B2 B3)))). Qed.
  Lemma BK_FPB : forall w, BK w -> caseB w -> FPB NO TOT0 w.
  Proof. intros w (B1 & B2 & B3 & _) (C1 & C2 & C3). exact (conj B1 (conj C1 (conj C2 (conj B2 (conj B3 C3))))). Qed.

  Ltac brun := aflat; unfold abind at 1; first [rewrite aret_eq | rewrite gs_eq | rewrite gr_eq | rewrite us_eq | rewrite uc_eq | rewrite ur_eq | idtac];
               cbv beta iota.

  Section Dispatch.
    Variable flush : Z.

    Lemma arm_CHECK_bk : forall s c r, WINV (mkW s c r) -> is_mode s = CHECK -> BK (mkW s c r) -> BKr (arm_CHECK (mkW s c r)).
    Proof.
      intros s c r HW E HB. pose proof HB as (B1 & B2 & B3 & HAB). cbn [w_s w_c w_r] in *.
      unfold WINV in HW. cbn [w_s w_c w_r] in HW. destruct HW as (HC & HR & _). regs_open HR.
      unfold arm_CHECK. brun.
      destruct (negb (is_wrap s =? 0)) eqn:EW.
      2:{
          brun. destruct HAB as [[A1 A2]|HCB].
          - apply FPr_BKr. unfold set_mode. aflat. eapply FPr_bind_run; [reflexivity|]. apply arm_LENGTH_fp.
            unfold FP. cbn [w_s w_c w_r wset_s]. sacc. repeat split; first [exact B1 | exact A1 | exact A2 | discriminate].
          - apply FPBr_BKr. unfold set_mode. aflat. eapply FPBr_bind_run; [reflexivity|]. apply arm_LENGTH_fpb.
            destruct HCB as (C1 & C2 & C3). unfold FPB. cbn [w_s w_c w_r wset_s]. sacc. repeat split; first [exact B1 | exact C1 | exact C2 | discriminate | right; left; reflexivity]. }
      aflat. unfold abind at 1.
      destruct (NEEDBITS_spec c 32 s r HR ltac:(lia)) as [(r1 & EQ & HR1 & HP1 & _)|(r1 & EQ & HR1 & HP1 & _)]; rewrite EQ;
        pose proof (pulled_out r r1 HP1) as (Eo1 & Ep1 & El1 & _).
      2:{ cbn [BKr]. split; [exact B1|]. split; [exact B2|]. split; [exact B3|].
          destruct HAB as [[A1 A2]|(C1 & C2 & C3)]; [left | right]; unfold caseA, caseB; cbn [w_s w_c w_r]; rewrite ?Eo1, ?Ep1, ?El1.
          - exact (conj A1 A2).
          - exact (conj C1 (conj C2 C3)). }
      cbv beta iota. pose proof HR1 as (_ & _ & _ & RP1 & RL1 & RPL1 & _).
      assert (Etot : wrap64 (ic_total_out c + wrap32 (ir_out r1 - ir_left r1)) = wrap64 (TOT0 + ir_put r1)).
      { destruct HAB as [[A1 A2]|(C1 & C2 & C3)]; cbn [w_s w_c w_r] in *.
        - rewrite Eo1, El1, A2, A1, <- B1, <- RPL, Ep1. replace (ir_put r + ir_left r - ir_left r) with (ir_put r) by lia. rewrite wrap32_id by lia. reflexivity.
        - rewrite Eo1, El1, C2, C1, Ep1. replace (ir_left r - ir_left r) with 0 by lia. change (wrap32 0) with 0. rewrite Z.add_0_r.
          rewrite wrap64_mod, wrap64_mod, Z.mod_mod by lia. reflexivity. }
      brun. brun. brun. brun. brun. sacc.
      set (OUT := wrap32 (ir_out r1 - ir_left r1)) in *.

      destruct (negb (Z.land (is_wrap s) 4 =? 0) && negb (OUT =? 0)).
      1: brun; unfold set_adler_check; brun; brun.
      2: brun.
      all: brun; sacc.
      all: match goal with |- BKr (?p ?w9) =>
             assert (HB9 : FPB NO TOT0 w9)
               by (unfold FPB; cbn [w_s w_c w_r]; sacc; rewrite Etot; repeat split; first [exact B1 | reflexivity | rewrite E; discriminate | left; exact E]);
             apply FPBr_BKr; destruct HB9 as (?&?&?&?&?&?); fpb end.
    Qed.

    Theorem dispatch_bk : forall s c r, WINV (mkW s c r) -> BK (mkW s c r) -> BKr (dispatch ivar_ref flush (mkW s c r)).
    Proof.
      intros s c r HW HB. pose proof HB as (B1 & B2 & B3 & HAB). cbn [w_s w_c w_r] in B1, B2, B3.
      unfold dispatch. unfold abind. rewrite gs_eq. cbv zeta.

      Ltac tryA HAB lem := lazymatch goal with |- BKr ((if is_mode ?s =? ?M then _ else _) _) =>
        destruct (Z.eqb_spec (is_mode s) M) as [E|?NE];
        [ destruct HAB as [HA|(_ & _ & HM)];
          [ apply FPr_BKr; apply lem; try exact E; apply BK_FPA; assumption
          | exfalso; unfold cmodes in HM; cbn [w_s w_c w_r] in HM; rewrite E in HM; destruct HM as [X|[X|[X|X]]]; discriminate X ]
        | ] end.

      Ltac tryAB HAB lemA lemB := lazymatch goal with |- BKr ((if is_mode ?s =? ?M then _ else _) _) =>
        destruct (Z.eqb_spec (is_mode s) M) as [E|?NE];
        [ destruct HAB as [HA|HCB];
          [ apply FPr_BKr; apply lemA; apply BK_FPA; assumption
          | apply FPBr_BKr; apply lemB; apply BK_FPB; assumption ]
        | ] end.
      tryA HAB (arm_HEAD_fp NO TOT0 NO ivar_ref). tryA HAB (arm_FLAGS_fp NO TOT0 NO). tryA HAB (arm_TIME_fp NO TOT0 NO). tryA HAB (arm_OS_fp NO TOT0 NO).
      tryA HAB (arm_EXLEN_fp NO TOT0 NO). tryA HAB (arm_EXTRA_fp NO TOT0 NO). tryA HAB (arm_NAME_fp NO TOT0 NO). tryA HAB (arm_COMMENT_fp NO TOT0 NO).
      tryA HAB (arm_HCRC_fp NO TOT0 NO). tryA HAB (arm_DICTID_fp NO TOT0 NO ivar_ref flush). tryA HAB (arm_DICT_fp NO TOT0 NO ivar_ref flush).
      tryA HAB (arm_TYPE_fp NO TOT0 NO ivar_ref flush). tryA HAB (arm_TYPEDO_fp NO TOT0 NO ivar_ref flush). tryA HAB (arm_STORED_fp NO TOT0 NO ivar_ref flush).
      tryA HAB (arm_COPY__fp NO TOT0 NO). tryA HAB (arm_COPY_fp NO TOT0 NO). tryA HAB (arm_TABLE_fp NO TOT0 NO ivar_ref flush).
      tryA HAB (arm_LENLENS_fp NO TOT0 NO ivar_ref flush). tryA HAB (arm_CODELENS_fp NO TOT0 NO ivar_ref flush).
      tryA HAB (arm_LEN__fp NO TOT0 NO ivar_ref). tryA HAB (arm_LEN_fp NO TOT0 NO ivar_ref). tryA HAB (arm_LENEXT_fp NO TOT0 NO ivar_ref).
      tryA HAB (arm_DIST_fp NO TOT0 NO ivar_ref). tryA HAB (arm_DISTEXT_fp NO TOT0 NO ivar_ref). tryA HAB (arm_MATCH_fp NO TOT0 NO ivar_ref).
      tryA HAB (arm_LIT_fp NO TOT0 NO).

      destruct (Z.eqb_spec (is_mode s) CHECK) as [E|NEck]; [exact (arm_CHECK_bk s c r HW E HB)|].
      tryAB HAB (arm_LENGTH_fp NO TOT0 NO) (arm_LENGTH_fpb NO TOT0).
      tryAB HAB (arm_DONE_fp NO TOT0 NO) (arm_DONE_fpb NO TOT0).
      tryAB HAB (arm_BAD_fp NO TOT0 NO) (arm_BAD_fpb NO TOT0).

      destruct (Z.eqb_spec (is_mode s) MEM) as [E|NE']; [exfalso; exact (B2 E)|].
      exfalso. unfold WINV in HW. cbn [w_s w_c w_r] in HW. destruct HW as (_ & _ & HMF & _). unfold MF in HMF.
      repeat match goal with N : is_mode s <> ?K |- _ => rewrite (proj2 (Z.eqb_neq _ _) N) in HMF; clear N end.
      destruct (Z.eqb_spec (is_mode s) SYNC) as [E|NE'']; [exact (B3 E)|].
      rewrite ?(proj2 (Z.eqb_neq _ _) NE'') in HMF. cbn [orb] in HMF. exact HMF.
    Qed.
  End Dispatch.
End BK.

Definition IPOST (zc : ZCall) (p : inflate_state * ZRet) : Prop :=
  let zr := snd p in
  0 <= zlength (zr_output zr) <= zc_avail_out zc
  /\ (zr_rc zr = Z_OK \/ zr_rc zr = Z_STREAM_END ->
      zs_total_out (zr_strm zr) = wrap64 (zs_total_out (zc_strm zc) + zlength (zr_output zr))).

Section Call.
  Variable flush : Z.

  Lemma inf_loop_bk_nat : forall NO TOT0 m w, WINV w -> BK NO TOT0 w -> PHI w < Z.of_nat m ->
    let '(stop, w') := iterZ (Z.of_nat m) (lstep flush) (fun w0 => (SLeave, w0)) w in
    WINV w' /\ BK NO TOT0 w' /\ match stop with SLeave => True | SRet rc => RETOK rc w' end.
  Proof.
    intros NO TOT0. induction m as [|m IH]; intros w HW HB HP.
    { exfalso. pose proof (PHI_nonneg w HW). cbn in HP. lia. }
    rewrite iterZ_step by lia. replace (Z.of_nat (S m) - 1) with (Z.of_nat m) by lia.
    unfold lstep at 1. destruct w as [s c r].
    pose proof (dispatch_safe flush (mkW s c r) s c r HW ltac:(lia)) as D.
    pose proof (dispatch_bk NO TOT0 flush s c r HW HB) as B.
    destruct (dispatch ivar_ref flush (mkW s c r)) as [u w'|w'|rc w']; cbn [BKr] in B.
    - destruct D as [HW' HP']. apply IH; [exact HW'|exact B|lia].
    - split; [exact D|]. split; [exact B|exact I].
    - split; [exact (proj1 D)|]. exact B.
  Qed.

  Lemma inf_loop_bk : forall NO TOT0 w, WINV w -> BK NO TOT0 w ->
    PHI w < 64 * (ic_avail_in (w_c w) + ic_avail_out (w_c w) + 64) ->
    let '(stop, w') := inf_loop ivar_ref flush w in
    WINV w' /\ BK NO TOT0 w' /\ match stop with SLeave => True | SRet rc => RETOK rc w' end.
  Proof.
    intros NO TOT0 w HW HB HP. unfold inf_loop. change (fun w0 : iw => _) with (lstep flush) at 1.
    pose proof (PHI_nonneg w HW).
    rewrite <- (Z2Nat.id (64 * (ic_avail_in (w_c w) + ic_avail_out (w_c w) + 64))) by lia.
    apply inf_loop_bk_nat; [exact HW|exact HB|]. rewrite Z2Nat.id by lia. exact HP.
  Qed.

  Theorem inflate_m_post : forall s zc ch p,
    INV s -> ZC zc -> ipure (inflate_m ivar_ref hooks_pure s zc flush) ch = Some p -> IPOST zc p.
  Proof.
    intros s zc ch p HI Hz E. pose proof Hz as (Hao & Hlen & Hby). pose proof (zlength_nonneg (zc_input zc)) as LN.
    unfold ipure in E. rewrite (inflate_m_W0 hooks_pure) in E by (apply INV_check; exact HI).
    destruct (Z.eq_dec (is_mode s) MEM) as [EM|NM].
    - rewrite (inf_loop_MEM flush (W0 s zc)) in E; cycle 1.
      { unfold W0, s_entry. cbn [w_s]. rewrite EM. change (MEM =? TYPE) with false. cbv iota. exact EM. }
      { cbn [W0 w_c icall_of_zcall ic_avail_in]. lia. }
      { cbn [W0 w_c icall_of_zcall ic_avail_out]. lia. }
      unfold sret in E. cbn [fst] in E. injection E; intros <-. unfold IPOST. cbn [snd W0 w_c zret_of_icall zr_output zr_rc icall_of_zcall ic_outbuf ic_next_out].
      rewrite arr_slice_length. split; [lia|]. intros [X|X]; discriminate X.
    - destruct (WINV_entry' s zc HI Hz) as [HW HP].
      assert (HB : BK (zc_avail_out zc) (zs_total_out (zc_strm zc)) (W0 s zc)).
      { unfold BK, caseA. cbn [W0 w_s w_c w_r icall_of_zcall ic_outbuf ic_total_out ir_out]. unfold arr_make. rewrite arr_len_init.
        split; [reflexivity|]. unfold s_entry.
        assert (NS : is_mode s <> SYNC) by (intros ES; destruct HI as (_ & _ & HM); rewrite ES in HM; exact HM).
        destruct (Z.eqb_spec (is_mode s) TYPE) as [ET|ET]; sacc; [split; [discriminate|]; split; [discriminate|] | split; [exact NM|]; split; [exact NS|]]; left; split; reflexivity. }
      pose proof (inf_loop_bk (zc_avail_out zc) (zs_total_out (zc_strm zc)) (W0 s zc) HW HB HP) as L.
      destruct (inf_loop ivar_ref flush (W0 s zc)) as [stop [s' c' r']]. destruct L as (HW' & HB' & HR').
      pose proof HW' as HW0. unfold WINV in HW'. cbn [w_s w_c w_r] in HW'. destruct HW' as (_ & HREG & _).
      pose proof HREG as (RN & RH & RNH & RP & RL & RPL & _ & _ & _ & RNO).
      destruct HB' as (B1 & B2 & B3 & HAB). unfold caseA, caseB in HAB. cbn [w_s w_c w_r] in B1, B2, B3, HAB.
      destruct stop as [|rc].
      +
        rewrite (inf_leave_eq hooks_pure) in E. unfold sbind in E.
        assert (TAIL : forall s2 ch',
                  match @sret CH _ (lv_fin flush s2 (c_rest c' r') r') ch' with MRet q => Some (fst q) | _ => None end = Some p -> IPOST zc p).
        { intros s2 ch' X. unfold sret in X. cbn [fst] in X. injection X; intros <-. unfold IPOST, lv_fin. cbv zeta.
          match goal with |- context [if ?cnd then _ else _] => destruct cnd end; cbn [fst snd zret_of_icall zr_output zr_rc zr_strm zstrm_of_icall zs_total_out];
            unfold c_rest; sacc; rewrite arr_slice_length.
          all: split; [clear - B1 RPL RP RL; lia|]; intros _.
          all: destruct HAB as [[A1 A2]|(C1 & C2 & C3)]; rewrite ?A1, ?A2, ?C1, ?C2.
          1,3: replace (zc_avail_out zc - ir_left r') with (ir_put r') by (clear - B1 RPL; lia); rewrite wrap32_id by (clear - B1 RPL RP RL RNO; lia);
               rewrite Z.max_r by exact RP; reflexivity.
          all: replace (ir_left r' - ir_left r') with 0 by lia; change (wrap32 0) with 0; rewrite Z.add_0_r; rewrite Z.max_r by exact RP;
               rewrite !wrap64_mod, Z.mod_mod by lia; reflexivity. }
        destruct (lv_cond flush (s_rest s' r') (c_rest c' r') r').
        * rewrite updatewindow_pure in E. cbn [mbind fst snd] in E.
          destruct (uw_pure (s_rest s' r') _ _ _ ch) as [s2|].
          -- exact (TAIL s2 ch E).
          -- unfold sret in E. injection E; intros <-. unfold IPOST, lv_mem. cbn [fst snd zret_of_icall zr_output zr_rc].
             destruct (lv_pre_fields (s_rest s' r') (c_rest c' r') r') as (_ & _ & _ & _ & F5 & F6). rewrite F5, F6. unfold c_rest. sacc.
             rewrite arr_slice_length. split; [clear - B1 RPL RP RL; lia|]. intros [X|X]; discriminate X.
        * unfold sret at 1 in E. cbn [mbind fst snd] in E. exact (TAIL (s_rest s' r') ch E).
      +
        unfold sret in E. cbn [fst] in E. injection E; intros <-. destruct HR' as [-> Hno].
        cbn [w_c w_r] in Hno. unfold IPOST. cbn [fst snd zret_of_icall zr_output zr_rc]. rewrite Hno, arr_slice_length.
        split; [clear - B1 RPL RP RL; lia|]. intros [X|X]; discriminate X.
  Qed.
End Call.
