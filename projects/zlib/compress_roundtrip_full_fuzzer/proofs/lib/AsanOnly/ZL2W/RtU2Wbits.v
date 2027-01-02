(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2W.RtU2Wbits — the uncompress2 stream's window bits stay 15 (            ,           ;           s5,
      pc-inflate's statement note          ).  NEW.  A MODEL fact (no premise beyond the program's own run):
    (1) [inflate_p_wbits]: the model's inflate keeps a NONZERO window size.  Only arm_HEAD writes is_wbits (the zlib
        header step and the gzip header step), and each does so only when it is 0 (Z/InflateArms l.591, l.610); every
        other arm, inflate_fast, the leave path (inf_leave: s_rest, updatewindow's updw_core, lv_fin / lv_mem) and the
        failure arm of inflate_p keep it.  Proved as [inflate_p_wbits0] WITHOUT INV (the requested form takes INV and
        does not use it), by the frame framework of Z/RefInflateEqB (Section Frame, per arm) at the invariant
        [is_wbits = K] for a nonzero K.
    (2) [zi_inflatePA_wbits]: (1) under W5A/A/Zg_infl_iface_flA.zi_inflatePA's let (2R's act and post read it).
    (3) [u2_wbits15]: every state of uncompress2's loop (Zc_u2facts.U2I, i.e. u2_reach from u2_x0) has window bits
        15: u2_x0's state is zi_init (is0 = ZTaintI.iinit_of g0, inflateInit2_m at MAX_WBITS = 15), and each
        u2_stepP true step's state is zic_inflate's, i.e. inflate_p's, so (1) applies.
    Consumer: pc-inflate's u2J_trip_call at INFLJ's region form 2R (RtU2TwinsS r2 inflate_JdMstmtR): (3) gives
    i_wszA (u2_is za x) = 2 ^ 15 = 32768, (2) + (3) the same for the call's post state. *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZProg ubsan_halts.Z.ZIface
  ubsan_halts.Z.InflateState ubsan_halts.Z.Inftrees ubsan_halts.Z.InflateFast ubsan_halts.Z.InflateArms
  ubsan_halts.Z.Inflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefInflateSafeD
  ubsan_halts.Z.RefInflateSafeH ubsan_halts.Z.RefInflateSafeS2 ubsan_halts.Z.RefInflateSafeFR.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefInflateEqF
  ubsan_halts.Z.RefInflate_runA ubsan_halts.Z.RefInflateRel ubsan_halts.Z.RefUpdWin1 ubsan_halts.Z.InflateCall.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefInflateInit1
  ubsan_halts.Z.RefInflateInit_run ubsan_halts.Z.HarnessSmall ubsan_halts.Z.ZApiInst ubsan_halts.Z.ZTaintI.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Z.ZApiInstC.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Prelim
  ubsan_halts.Spec.ZApi ubsan_halts.Spec.ZApiC ubsan_halts.Spec.ZHarnessL ubsan_halts.Spec.ZHarnessC
  ubsan_halts.Spec.ZInstC.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5A.A.Zg_infl_iface_flA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.W5P.P.Zc_u2facts.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.slia ::=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.A.ZG_dkit.slia_A_ZG_dkit. (* slia pin (        applier):
  winner A/ZG_dkit.v *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.


(** ** The frame: every arm keeps a nonzero window size (Z/RefInflateEqB's Section Frame, at [is_wbits = K]) *)
Section WFrame.
  Variable K : Z.
  Hypothesis KNZ : K <> 0.

  Definition FW (w : iw) : Prop := is_wbits (w_s w) = K.
  Definition FWr {A} (res : ares A) : Prop :=
    match res with ARun _ w => FW w | ALeave w => FW w | ARet _ w => FW w end.

  Section Rules.
    Context {A B : Type}.
    Lemma FWr_bind : forall (m : AM A) (f : A -> AM B) w,
      FWr (m w) -> (forall a w', FW w' -> FWr (f a w')) -> FWr (abind m f w).
    Proof. intros m f w Hm Hf. unfold abind. destruct (m w) as [a w'|w'|rc w']; [exact (Hf a w' Hm) | exact Hm | exact Hm]. Qed.
    Lemma FWr_bind_run : forall (m : AM A) (f : A -> AM B) w a w',
      m w = ARun a w' -> FWr (f a w') -> FWr (abind m f w).
    Proof. intros m f w a w' E H. unfold abind. rewrite E. exact H. Qed.
  End Rules.

  Lemma restore_fw : forall w, FW w -> FWr (amodify RESTORE w).
  Proof. intros [s c r] F. unfold FWr, amodify, RESTORE, FW in *. cbn [w_s w_c w_r] in *. sacc. exact F. Qed.

  Lemma fast_fw : forall w, FW w -> FWr (amodify (fun w0 => LOAD (inflate_fast (RESTORE w0))) w).
  Proof.
    intros [s c r] F. unfold FW in F. cbn [w_s] in F. unfold FWr, amodify, RESTORE. cbn [w_s w_c w_r].
    match goal with |- context [inflate_fast (mkW ?a ?b ?d)] =>
      rewrite (inflate_fast_eqo a b d); destruct (ff_loopo a b d) as [f mm] end.
    unfold ff_posto, LOAD. cbv zeta.
    destruct mm as [[md [mg|]]|]; cbn [w_s w_c w_r]; unfold wset_r, FW; cbn [w_s w_c w_r]; sacc; exact F.
  Qed.

  Ltac fw_state :=
    first [ assumption
          | unfold FW; cbn [w_s w_c w_r wset_s wset_c wset_r RESTORE]; unfold fixedtables; sacc;
            first [ assumption
                  | repeat match goal with |- context [if ?b then _ else _] => destruct b end; sacc; assumption ] ].

  (* the lemmas below are found by the name of the arm; unfolding the other arms on the way takes minutes *)
  Create HintDb fw discriminated.
  #[local] Hint Constants Opaque : fw.

  Ltac fw_step :=
    cbv beta zeta;
    lazymatch goal with
    | |- forall a w, FW w -> _ => let HF := fresh "HF" in intros ? ? HF; unfold FW in HF
    | |- FWr (ARun _ _) => unfold FWr; fw_state
    | |- FWr (ALeave _) => unfold FWr; fw_state
    | |- FWr (ARet _ _) => unfold FWr; fw_state
    | |- FWr (abind (gs _) _ _) => eapply FWr_bind_run; [reflexivity|]
    | |- FWr (abind (gr _) _ _) => eapply FWr_bind_run; [reflexivity|]
    | |- FWr (abind (gc _) _ _) => eapply FWr_bind_run; [reflexivity|]
    | |- FWr (abind aget _ _) => eapply FWr_bind_run; [reflexivity|]
    | |- FWr (abind (BITS _) _ _) => eapply FWr_bind_run; [reflexivity|]
    | |- FWr (abind HOLD _ _) => eapply FWr_bind_run; [reflexivity|]
    | |- FWr (abind (us _) _ _) => eapply FWr_bind_run; [reflexivity|]
    | |- FWr (abind (uc _) _ _) => eapply FWr_bind_run; [reflexivity|]
    | |- FWr (abind (ur _) _ _) => eapply FWr_bind_run; [reflexivity|]
    | |- FWr (abind (amodify RESTORE) _ _) => eapply FWr_bind_run; [reflexivity|]
    | |- FWr (abind _ _ _) => apply FWr_bind; [|]
    (* the header steps: the window-bits write is guarded by [is_wbits = 0], false here *)
    | |- FWr ((if (is_wbits ?x =? 0) then _ else _) _) =>
        let E := fresh "E" in
        assert (E : (is_wbits x =? 0) = false) by (apply Z.eqb_neq; congruence); rewrite E; cbv iota
    | |- FWr (if (is_wbits ?x =? 0) then _ else _) =>
        let E := fresh "E" in
        assert (E : (is_wbits x =? 0) = false) by (apply Z.eqb_neq; congruence); rewrite E; cbv iota
    | |- FWr ((if ?b then _ else _) _) => destruct b
    | |- FWr (if ?b then _ else _) => destruct b
    | |- FWr ((match ?x with _ => _ end) _) => destruct x
    | |- FWr (match ?x with _ => _ end) => destruct x
    | |- FWr (amodify RESTORE _) => apply restore_fw; fw_state
    | |- FWr (amodify _ _) => apply fast_fw; fw_state
    | |- FWr _ =>
        first [ solve [eauto 3 with fw nocore]
              | progress (cbv beta zeta delta [aret aleave areturn aget agets gs gc gr us uc ur BITS HOLD DROPBITS INITBITS BYTEBITS
                                              set_mode set_msg go_bad set_adler_check CRC2 CRC4 aux set_back add_back set_lens
                                              PULLBYTE crc_input NEEDBITS DECODE1 DECODE2]) ]
    end.
  Ltac fw := repeat fw_step.

  Hint Extern 1 (FW _) => fw_state : fw.

  Lemma NEEDBITS_k_fw : forall k n w, FW w -> FWr (NEEDBITS_k k n w).
  Proof. induction k as [|k IH]; intros n w F; unfold FW in F; cbn [NEEDBITS_k]; fw. Qed.
  Lemma NEEDBITS_fw : forall n w, FW w -> FWr (NEEDBITS n w).
  Proof. intros n w HF. unfold NEEDBITS. apply NEEDBITS_k_fw. exact HF. Qed.
  Hint Resolve NEEDBITS_fw : fw.

  Lemma DECODE_k_fw : forall k p index need w, FW w -> FWr (DECODE_k k p index need w).
  Proof. induction k as [|k IH]; intros p index need w F; unfold FW in F; cbn [DECODE_k]; fw. Qed.
  Lemma DECODE1_fw : forall p n w, FW w -> FWr (DECODE1 p n w).
  Proof. intros p n w HF. unfold DECODE1. apply DECODE_k_fw. exact HF. Qed.
  Lemma DECODE2_fw : forall p l w, FW w -> FWr (DECODE2 p l w).
  Proof. intros p l w HF. unfold DECODE2. apply DECODE_k_fw. exact HF. Qed.
  Hint Resolve DECODE1_fw DECODE2_fw : fw.

  Lemma lens_repeat_fw : forall copy len w, FW w -> FWr (lens_repeat copy len w).
  Proof.
    intros copy len [s c r] F. unfold FW in F. cbn [w_s] in F. unfold lens_repeat, us, FWr. cbn [w_s w_c w_r wset_s].
    lazymatch goal with |- context [loopZ ?n ?st ?a] => destruct (loopZ n st a) as [[l h] cp] end.
    unfold FW. cbn [w_s w_c w_r]. sacc. exact F.
  Qed.
  Hint Resolve lens_repeat_fw : fw.

  Lemma arm_DONE_fw : forall w, FW w -> FWr (arm_DONE w).
  Proof. intros w F. unfold FW in F. unfold arm_DONE. fw. Qed.
  Hint Resolve arm_DONE_fw : fw.
  Lemma arm_LENGTH_fw : forall w, FW w -> FWr (arm_LENGTH w).
  Proof. intros w F. unfold FW in F. unfold arm_LENGTH. fw. Qed.
  Hint Resolve arm_LENGTH_fw : fw.
  Lemma arm_BAD_fw : forall w, FW w -> FWr (arm_BAD w).
  Proof. intros w F. unfold FW in F. unfold arm_BAD. fw. Qed.
  Hint Resolve arm_BAD_fw : fw.
  Lemma arm_MEM_fw : forall w, FW w -> FWr (arm_MEM w).
  Proof. intros w F. unfold FW in F. unfold arm_MEM. fw. Qed.
  Hint Resolve arm_MEM_fw : fw.
  Lemma arm_SYNC_fw : forall w, FW w -> FWr (arm_SYNC w).
  Proof. intros w F. unfold FW in F. unfold arm_SYNC. fw. Qed.
  Hint Resolve arm_SYNC_fw : fw.
  Lemma arm_CHECK_fw : forall w, FW w -> FWr (arm_CHECK w).
  Proof. intros w F. unfold FW in F. unfold arm_CHECK. fw. Qed.
  Hint Resolve arm_CHECK_fw : fw.
  Lemma arm_LIT_fw : forall w, FW w -> FWr (arm_LIT w).
  Proof. intros w F. unfold FW in F. unfold arm_LIT. fw. Qed.
  Hint Resolve arm_LIT_fw : fw.
  Lemma arm_MATCH_fw : forall iv w, FW w -> FWr (arm_MATCH iv w).
  Proof. intros iv w F. unfold FW in F. unfold arm_MATCH. fw. Qed.
  Hint Resolve arm_MATCH_fw : fw.
  Lemma arm_DISTEXT_fw : forall iv w, FW w -> FWr (arm_DISTEXT iv w).
  Proof. intros iv w F. unfold FW in F. unfold arm_DISTEXT. fw. Qed.
  Hint Resolve arm_DISTEXT_fw : fw.
  Lemma arm_DIST_fw : forall iv w, FW w -> FWr (arm_DIST iv w).
  Proof. intros iv w F. unfold FW in F. unfold arm_DIST. fw. Qed.
  Hint Resolve arm_DIST_fw : fw.
  Lemma arm_LENEXT_fw : forall iv w, FW w -> FWr (arm_LENEXT iv w).
  Proof. intros iv w F. unfold FW in F. unfold arm_LENEXT. fw. Qed.
  Hint Resolve arm_LENEXT_fw : fw.
  Lemma arm_LEN_fw : forall iv w, FW w -> FWr (arm_LEN iv w).
  Proof. intros iv w F. unfold FW in F. unfold arm_LEN. fw. Qed.
  Hint Resolve arm_LEN_fw : fw.
  Lemma arm_LEN__fw : forall iv w, FW w -> FWr (arm_LEN_ iv w).
  Proof. intros iv w F. unfold FW in F. unfold arm_LEN_. fw. Qed.
  Hint Resolve arm_LEN__fw : fw.
  Lemma codelens_body_fw : forall w, FW w -> FWr (codelens_body w).
  Proof. intros w F. unfold FW in F. unfold codelens_body. fw. Qed.
  Hint Resolve codelens_body_fw : fw.
  Lemma codelens_while_fw : forall k w, FW w -> FWr (codelens_while k w).
  Proof. induction k as [|k IH]; intros w F; unfold FW in F; cbn [codelens_while]; fw. Qed.
  Hint Resolve codelens_while_fw : fw.
  Lemma arm_CODELENS_fw : forall iv flush w, FW w -> FWr (arm_CODELENS iv flush w).
  Proof. intros iv flush w F. unfold FW in F. unfold arm_CODELENS. fw. Qed.
  Hint Resolve arm_CODELENS_fw : fw.
  Lemma lenlens_while1_fw : forall k w, FW w -> FWr (lenlens_while1 k w).
  Proof. induction k as [|k IH]; intros w F; unfold FW in F; cbn [lenlens_while1]; fw. Qed.
  Hint Resolve lenlens_while1_fw : fw.
  Lemma lenlens_while2_fw : forall k w, FW w -> FWr (lenlens_while2 k w).
  Proof. induction k as [|k IH]; intros w F; unfold FW in F; cbn [lenlens_while2]; fw. Qed.
  Hint Resolve lenlens_while2_fw : fw.
  Lemma arm_LENLENS_fw : forall iv flush w, FW w -> FWr (arm_LENLENS iv flush w).
  Proof. intros iv flush w F. unfold FW in F. unfold arm_LENLENS. fw. Qed.
  Hint Resolve arm_LENLENS_fw : fw.
  Lemma arm_TABLE_fw : forall iv flush w, FW w -> FWr (arm_TABLE iv flush w).
  Proof. intros iv flush w F. unfold FW in F. unfold arm_TABLE. fw. Qed.
  Hint Resolve arm_TABLE_fw : fw.
  Lemma arm_COPY_fw : forall w, FW w -> FWr (arm_COPY w).
  Proof. intros w F. unfold FW in F. unfold arm_COPY. fw. Qed.
  Hint Resolve arm_COPY_fw : fw.
  Lemma arm_COPY__fw : forall w, FW w -> FWr (arm_COPY_ w).
  Proof. intros w F. unfold FW in F. unfold arm_COPY_. fw. Qed.
  Hint Resolve arm_COPY__fw : fw.
  Lemma arm_STORED_fw : forall iv flush w, FW w -> FWr (arm_STORED iv flush w).
  Proof. intros iv flush w F. unfold FW in F. unfold arm_STORED. fw. Qed.
  Hint Resolve arm_STORED_fw : fw.
  Lemma arm_TYPEDO_fw : forall iv flush w, FW w -> FWr (arm_TYPEDO iv flush w).
  Proof. intros iv flush w F. unfold FW in F. unfold arm_TYPEDO. fw. Qed.
  Hint Resolve arm_TYPEDO_fw : fw.
  Lemma arm_TYPE_fw : forall iv flush w, FW w -> FWr (arm_TYPE iv flush w).
  Proof. intros iv flush w F. unfold FW in F. unfold arm_TYPE. fw. Qed.
  Hint Resolve arm_TYPE_fw : fw.
  Lemma arm_DICT_fw : forall iv flush w, FW w -> FWr (arm_DICT iv flush w).
  Proof. intros iv flush w F. unfold FW in F. unfold arm_DICT. fw. Qed.
  Hint Resolve arm_DICT_fw : fw.
  Lemma arm_DICTID_fw : forall iv flush w, FW w -> FWr (arm_DICTID iv flush w).
  Proof. intros iv flush w F. unfold FW in F. unfold arm_DICTID. fw. Qed.
  Hint Resolve arm_DICTID_fw : fw.
  Lemma arm_HCRC_fw : forall w, FW w -> FWr (arm_HCRC w).
  Proof. intros w F. unfold FW in F. unfold arm_HCRC. fw. Qed.
  Hint Resolve arm_HCRC_fw : fw.
  Lemma name_like_fw : forall fl w, FW w -> FWr (name_like fl w).
  Proof. intros fl w F. unfold FW in F. unfold name_like. fw. Qed.
  Hint Resolve name_like_fw : fw.
  Lemma arm_COMMENT_fw : forall w, FW w -> FWr (arm_COMMENT w).
  Proof. intros w F. unfold FW in F. unfold arm_COMMENT. fw. Qed.
  Hint Resolve arm_COMMENT_fw : fw.
  Lemma arm_NAME_fw : forall w, FW w -> FWr (arm_NAME w).
  Proof. intros w F. unfold FW in F. unfold arm_NAME. fw. Qed.
  Hint Resolve arm_NAME_fw : fw.
  Lemma arm_EXTRA_fw : forall w, FW w -> FWr (arm_EXTRA w).
  Proof. intros w F. unfold FW in F. unfold arm_EXTRA. fw. Qed.
  Hint Resolve arm_EXTRA_fw : fw.
  Lemma arm_EXLEN_fw : forall w, FW w -> FWr (arm_EXLEN w).
  Proof. intros w F. unfold FW in F. unfold arm_EXLEN. fw. Qed.
  Hint Resolve arm_EXLEN_fw : fw.
  Lemma arm_OS_fw : forall w, FW w -> FWr (arm_OS w).
  Proof. intros w F. unfold FW in F. unfold arm_OS. fw. Qed.
  Hint Resolve arm_OS_fw : fw.
  Lemma arm_TIME_fw : forall w, FW w -> FWr (arm_TIME w).
  Proof. intros w F. unfold FW in F. unfold arm_TIME. fw. Qed.
  Hint Resolve arm_TIME_fw : fw.
  Lemma arm_FLAGS_fw : forall w, FW w -> FWr (arm_FLAGS w).
  Proof. intros w F. unfold FW in F. unfold arm_FLAGS. fw. Qed.
  Hint Resolve arm_FLAGS_fw : fw.
  Lemma arm_HEAD_fw : forall iv w, FW w -> FWr (arm_HEAD iv w).
  Proof. intros iv w F. unfold FW in F. unfold arm_HEAD. fw. Qed.
  Hint Resolve arm_HEAD_fw : fw.

  Lemma dispatch_fw : forall iv flush w, FW w -> FWr (dispatch iv flush w).
  Proof. intros iv flush w F. unfold FW in F. unfold dispatch. fw. Qed.

  Lemma inf_loop_fw : forall flush w, FW w -> FW (snd (inf_loop ivar_ref flush w)).
  Proof using K KNZ.
    intros flush w F. unfold inf_loop.
    apply (iterZ_ind2 FW (fun p => FW (snd p))); [| intros a Ha; exact Ha | exact F].
    intros a Ha. cbv beta. pose proof (dispatch_fw ivar_ref flush a Ha) as D.
    destruct (dispatch ivar_ref flush a) as [u a'|a'|rc a']; exact D.
  Qed.
End WFrame.

(** ** The leave path keeps the window size *)
Lemma updw_core_wbits : forall s src end_ copy, is_wbits (updw_core s src end_ copy) = is_wbits s.
Proof.
  intros s src end_ copy. unfold updw_core.
  assert (W1 : is_wbits (sA s) = is_wbits s) by (unfold sA; destruct (is_wsize s =? 0); sacc; reflexivity).
  revert W1. generalize (sA s) as s1. intros s1 W1. cbv zeta.
  repeat match goal with |- context [if ?b then _ else _] => destruct b end; sacc; exact W1.
Qed.

Lemma uw_pure_wbits : forall s src end_ copy ch s2, uw_pure s src end_ copy ch = Some s2 -> is_wbits s2 = is_wbits s.
Proof.
  intros s src end_ copy ch s2 E. unfold uw_pure in E. destruct (is_window_blk s) as [b|].
  - injection E as <-. apply updw_core_wbits.
  - destruct ch as [[b g]|]; [| discriminate E]. injection E as <-. rewrite updw_core_wbits. sacc. reflexivity.
Qed.

Lemma lv_fin_wbits : forall flush s c r, is_wbits (fst (lv_fin flush s c r)) = is_wbits s.
Proof.
  intros flush s c r. unfold lv_fin. cbv zeta.
  lazymatch goal with |- context [if ?b then _ else _] => destruct b end; cbn [fst]; sacc; reflexivity.
Qed.

Lemma lv_mem_wbits : forall s c r, is_wbits (fst (lv_mem s c r)) = is_wbits s.
Proof.
  intros s c r. unfold lv_mem, lv_pre. cbv zeta.
  lazymatch goal with |- context [if ?b then _ else _] => destruct b end; cbn [fst]; sacc; reflexivity.
Qed.

(** ** (1) the model's inflate keeps a nonzero window size *)
Lemma inflate_p_wbits0 : forall ans s zc fl, is_wbits s <> 0 ->
  is_wbits (fst (fst (inflate_p ans s zc fl))) = is_wbits s.
Proof.
  intros ans s zc fl NZ. unfold inflate_p.
  destruct (inflateStateCheck s) eqn:HC.
  - unfold inflate_m. rewrite HC. unfold sret. cbn [fst]. reflexivity.
  - rewrite (inflate_m_W0 dhooks) by exact HC.
    assert (F0 : FW (is_wbits s) (W0 s zc)).
    { unfold FW, W0, s_entry. cbn [w_s]. destruct (is_mode s =? TYPE); sacc; reflexivity. }
    pose proof (inf_loop_fw (is_wbits s) NZ fl (W0 s zc) F0) as L.
    destruct (inf_loop ivar_ref fl (W0 s zc)) as [stop [s' c' r']]. unfold FW in L. cbn [snd w_s] in L.
    destruct stop as [|rc].
    + rewrite inf_leave_eq. unfold sbind.
      assert (WR : is_wbits (s_rest s' r') = is_wbits s) by (unfold s_rest; sacc; exact L).
      destruct (lv_cond fl (s_rest s' r') (c_rest c' r') r').
      * rewrite updatewindow_dh. cbn [mbind fst snd].
        destruct (uw_pure (s_rest s' r') _ _ _ ans) as [s2|] eqn:EU; unfold sret; cbn [fst snd].
        -- rewrite lv_fin_wbits, (uw_pure_wbits _ _ _ _ _ _ EU). exact WR.
        -- rewrite lv_mem_wbits. exact WR.
      * unfold sret. cbn [mbind fst snd]. rewrite lv_fin_wbits. exact WR.
    + unfold sret. cbn [fst snd]. exact L.
Qed.

Lemma inflate_p_wbits : forall ans s zc fl, INV s -> is_wbits s <> 0 ->
  is_wbits (fst (fst (inflate_p ans s zc fl))) = is_wbits s.
Proof. intros ans s zc fl _ NZ. exact (inflate_p_wbits0 ans s zc fl NZ). Qed.

(** ** (2) the same at the A layer's region form *)
Corollary zi_inflatePA_wbits : forall fl inp (x : istream) aout ok, INV (iz_s x) -> is_wbits (iz_s x) <> 0 ->
  is_wbits (iz_s (fst (fst (fst (fst
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.Zg_infl_iface_flA.zi_inflatePA fl inp x
    aout ok)))))) = is_wbits (iz_s x).
Proof.
  intros fl inp x aout ok _ NZ. unfold
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.Zg_infl_iface_flA.zi_inflatePA.
  pose proof (inflate_p_wbits0 (wans ok) (iz_s x)
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.Zg_infl_iface_flA.zi_zcallPA inp x aout) fl
    NZ) as W.
  destruct (inflate_p (wans ok) (iz_s x)
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.Zg_infl_iface_flA.zi_zcallPA inp x aout)
    fl) as [[s' zr] b]. cbn [fst iz_s] in W |- *. exact W.
Qed.

(** ** (3) uncompress2's run: every state of its loop has window bits 15 *)
#[local] Transparent the_zapiC.

Lemma zi_init_wbits : is_wbits (iz_s zi_init) = 15.
Proof. change (iz_s zi_init) with is0. rewrite is0_of. unfold iinit_of, ireset_s, s_pre. sacc. reflexivity. Qed.

Lemma u2_step_wbits : forall (x x1 : u2L the_zapiC), u2_stepP the_zapiC true x = inl x1 ->
  is_wbits (iz_s (u2_is the_zapiC x)) <> 0 -> is_wbits (iz_s (u2_is the_zapiC x1)) = is_wbits (iz_s (u2_is the_zapiC x)).
Proof.
  intros x x1 E NZ. unfold u2_stepP in E. destruct (u2_refill the_zapiC x) as [[[ao lf] ai] ln].
  cbv delta [the_zapiC] in E, NZ |- *. cbn [ic_inflate
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.ZApiInstC.zinstC] in E. unfold
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.ZApiInstC.zic_inflate in E.
  lazymatch type of E with context [inflate_p ?a ?s ?zc ?fl] =>
    pose proof (inflate_p_wbits0 a s zc fl NZ) as W; destruct (inflate_p a s zc fl) as [[s' zr] b] end.
  cbn [fst] in W. cbv beta iota zeta in E.
  destruct (u_step_ok ai ao (zr_consumed zr) (zr_output zr) (zr_rc zr)); [| discriminate E].
  destruct (zr_rc zr =? Z_OK); [| discriminate E]. injection E as <-. cbn [u2_is iz_s]. exact W.
Qed.

Corollary u2_wbits15 : forall dlen src (x : u2L the_zapiC),
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.W5P.P.Zc_u2facts.U2I dlen src x ->
  is_wbits (iz_s (u2_is the_zapiC x)) = 15.
Proof.
  intros dlen src x ((k & Hk) & _).
  assert (G : forall n (x0 x' : u2L the_zapiC), is_wbits (iz_s (u2_is the_zapiC x0)) = 15 ->
                iterNL n (u2_stepP the_zapiC true) x0 = inl x' -> is_wbits (iz_s (u2_is the_zapiC x')) = 15).
  { induction n as [|n IH]; intros x0 x' H0 E; cbn [iterNL] in E.
    - injection E as <-. exact H0.
    - destruct (u2_stepP the_zapiC true x0) as [x1|r] eqn:ES; [| discriminate E].
      apply (IH x1 x'); [| exact E]. rewrite (u2_step_wbits x0 x1 ES) by (rewrite H0; discriminate). exact H0. }
  apply (G k (u2_x0 the_zapiC dlen src) x); [| exact Hk].
  cbv delta [the_zapiC]. cbn [u2_x0 u2_is ic_init
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.ZApiInstC.zinstC]. exact zi_init_wbits.
Qed.
