(*         2026-11-02 (HNE-2 plain P5; image-free): no arm and no fast path writes is_window_blk, so a call whose state
   already has a window asks for none (the leave asks only at window_blk None). gzio's R case needs it when the handle
   holds a window (IRealS.gi_inflate_of's `Some _` branch runs the model at ans None). GzIL/InflateWinLenR's kp
   pattern at the window block in place of the window's length. NEW. *)
From Stdlib Require Import ZArith Lia Bool.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateFast InflateArms Inflate
  HarnessFacts InflatePHead InflateCall InflateWbFrame.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require Import InflateLeave.
Local Open Scope Z_scope.

Lemma fast_window_blk : forall w, is_window_blk (w_s (inflate_fast w)) = is_window_blk (w_s w).
Proof.
  intros [s c r]. unfold inflate_fast. cbv zeta. cbn [w_s w_c w_r].
  destruct (iterZ _ _ _ _) as [f [[mode [msg|]]|]]; reflexivity.
Qed.

Section Wb.
  Variable B : option blk.
  Definition WBS (s : inflate_state) : Prop := is_window_blk s = B.

  Lemma kp_crc_input_wb : forall n, kp WBS (crc_input n). Proof. intros n [s c r] H. exact H. Qed.

  Lemma kp_fast_wb : kp WBS (amodify (fun w => LOAD (inflate_fast (RESTORE w)))).
  Proof.
    apply kp_amodify. intros w Hw. unfold WBS in *.
    change (w_s (LOAD (inflate_fast (RESTORE w)))) with (w_s (inflate_fast (RESTORE w))).
    rewrite fast_window_blk. destruct w as [s c r]. exact Hw.
  Qed.
End Wb.

Ltac cbwb := cbn [is_window_blk iset_mode iset_last iset_wrap iset_havedict iset_flags iset_dmax iset_check
  iset_total iset_head iset_wbits iset_wsize iset_whave iset_wnext iset_window iset_window_blk iset_hold iset_bits
  iset_length iset_offset iset_extra iset_lencode iset_distcode iset_lenbits iset_distbits iset_ncode iset_nlen
  iset_ndist iset_have iset_next iset_lens iset_work iset_codes iset_sane iset_back iset_was iset_self_blk] in *.

Ltac wb_us := let s := fresh "s" in let Hs := fresh "Hs" in intros s Hs; unfold WBS in Hs |- *; cbv beta;
  repeat match goal with |- context [match ?e with pair _ _ => _ end] => destruct e end;
  cbwb; exact Hs.

Section Arms.
  Variable iv : ivariant.
  Variable flush : Z.
  Variable B : option blk.

  Ltac kp_t := first [assumption | kp_t0]
  with kp_t0 :=
    lazymatch goal with
    | |- kp _ (abind (gs (fun s => s)) _) => apply kp_gs_id; intros ?; kp_t
    | |- kp _ (abind aget _) => apply kp_aget; intros ?; kp_t
    | |- kp _ (abind _ _) => apply kp_bind; [kp_t| intros ?; kp_t]
    | |- kp _ (if _ then _ else _) => apply kp_ifd; let E := fresh "E" in intros E; kp_t
    | |- kp _ (match ?e with pair _ _ => _ end) => destruct e; kp_t
    | |- kp _ (match ?e with Some _ => _ | None => _ end) => destruct e; kp_t
    | |- kp _ (aret _) => apply kp_ret
    | |- kp _ aleave => apply kp_leave
    | |- kp _ (areturn _) => apply kp_return
    | |- kp _ (gr _) => apply kp_gr
    | |- kp _ (ur _) => apply kp_ur
    | |- kp _ (uc _) => apply kp_uc
    | |- kp _ (gs _) => apply kp_gs
    | |- kp _ (us _) => apply kp_us; wb_us
    | |- kp _ PULLBYTE => apply kp_PULLBYTE
    | |- kp _ (NEEDBITS_k _ _) => apply kp_NEEDBITS_k
    | |- kp _ (DECODE_k _ _ _ _) => apply kp_DECODE_k
    | |- kp _ (crc_input _) => apply kp_crc_input_wb
    | |- kp _ (amodify (fun w => LOAD (inflate_fast (RESTORE w)))) => apply kp_fast_wb
    | |- kp _ (amodify RESTORE) => apply kp_amodify; intros [? ? ?] ?; assumption
    | |- kp _ (fun w => _) => let w := fresh "w" in let Hw := fresh "Hw" in intros w Hw; destruct w; cbv beta;
                              cbn [w_s w_c w_r] in Hw |- *;
                              repeat match goal with |- context [match ?e with pair _ _ => _ end] =>
                                       lazymatch e with pair _ _ => fail | _ => destruct e end end;
                              cbn [rkp w_s wset_s wset_c wset_r]; first [exact Hw | (unfold WBS in *; cbwb; exact Hw)]
    | |- kp _ _ => progress unfold NEEDBITS, HOLD, BITS, DROPBITS, INITBITS, BYTEBITS, set_mode, set_msg, go_bad,
                    set_adler_check, CRC2, CRC4, DECODE1, DECODE2, aux, set_back, add_back, set_lens, lens_repeat; kp_t
    | |- kp _ _ => progress cbv zeta; kp_t
    end.

  Lemma kp_lenlens_while1_wb : forall k, kp (WBS B) (lenlens_while1 k).
  Proof. induction k as [|k IH]; cbn [lenlens_while1]; kp_t. Qed.
  Lemma kp_lenlens_while2_wb : forall k, kp (WBS B) (lenlens_while2 k).
  Proof. induction k as [|k IH]; cbn [lenlens_while2]; kp_t. Qed.
  Lemma kp_codelens_body_wb : kp (WBS B) codelens_body.
  Proof. unfold codelens_body. kp_t. Qed.
  Lemma kp_codelens_while_wb : forall k, kp (WBS B) (codelens_while k).
  Proof. pose proof kp_codelens_body_wb. induction k as [|k IH]; cbn [codelens_while]; kp_t. Qed.

  Lemma kp_dispatch_wb : kp (WBS B) (dispatch iv flush).
  Proof.
    pose proof (kp_lenlens_while1_wb 19) as W1. pose proof (kp_lenlens_while2_wb 19) as W2.
    pose proof (kp_codelens_while_wb 321) as W3.
    unfold dispatch. apply kp_gs_id; intros s. cbv zeta.
    repeat (apply kp_ifd; intros _).
    all: unfold arm_HEAD, arm_FLAGS, arm_TIME, arm_OS, arm_EXLEN, arm_EXTRA, arm_NAME, arm_COMMENT, arm_HCRC, name_like,
           arm_DICTID, arm_DICT, arm_TYPE, arm_TYPEDO, arm_STORED, arm_COPY_, arm_COPY, arm_TABLE, arm_LENLENS, arm_CODELENS,
           arm_LEN_, arm_LEN, arm_LENEXT, arm_DIST, arm_DISTEXT, arm_MATCH, arm_LIT, arm_CHECK, arm_LENGTH, arm_DONE,
           arm_BAD, arm_MEM, arm_SYNC.
    all: kp_t.
  Qed.
End Arms.

Lemma inf_loop_wb : forall iv flush B w, WBS B (w_s w) -> WBS B (w_s (snd (inf_loop iv flush w))).
Proof.
  intros iv flush B w Hw. unfold inf_loop.
  apply (iterZ_inv (fun w => WBS B (w_s w)) (fun p => WBS B (w_s (snd p)))); [| intros a Ha; exact Ha| exact Hw].
  intros a Ha. pose proof (kp_dispatch_wb iv flush B a Ha) as X.
  destruct (dispatch iv flush a) as [u a'|a'|rc a']; exact X.
Qed.

(** a state that holds a window: the call asks for none *)
Theorem inflate_p_noask : forall iv ans s zc flush, is_window_blk s <> None -> snd (inflate_p iv ans s zc flush) = None.
Proof.
  intros iv ans s zc flush NB. destruct (inflateStateCheck s) eqn:Hc.
  - unfold inflate_p. rewrite Hc. reflexivity.
  - rewrite (inflate_p_entry iv ans s zc flush Hc).
    assert (E0 : WBS (is_window_blk s) (w_s (wentry (sent s) (icall_of_zcall zc)))).
    { unfold WBS, sent. unfold wentry, LOAD. cbn [w_s wset_r wset_s].
      destruct (is_mode s =? TYPE); cbwb; reflexivity. }
    pose proof (inf_loop_wb iv flush (is_window_blk s) _ E0) as X.
    destruct (inf_loop iv flush _) as [[|rc] [s' c' r']]; cbn [snd w_s] in X |- *; [| reflexivity].
    unfold inf_leave_p. rewrite RESTORE_eq. cbn [w_s w_c w_r]. unfold WBS in X.
    destruct (leave_need _ _ _ _); [| reflexivity].
    cbn [is_window_blk iset_bits iset_hold]. rewrite X.
    destruct (is_window_blk s) eqn:EB; [reflexivity| exfalso; apply NB; reflexivity].
Qed.
