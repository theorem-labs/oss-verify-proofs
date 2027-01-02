(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*                    (HNE-2, both builds; image-free): an inflate call whose window grant is None keeps the window's
   length. No arm and no fast path writes the window; the leave without a grant only blits into it (uw_core, by
   arr_len_blit) or goes to MEM. gzio's post needs it for the twin (srepS_at's window cells, writability and
   placement are the entry's) and for the model state (iblocks reads the window's length). InflateWbFrame's kp
   pattern, as GzIL's InflatePostR. NEW. *)
From Stdlib Require Import ZArith Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.Prog
  ubsan_halts.ZlibSpec.zmodel.ZIface ubsan_halts.ZlibSpec.zmodel.InflateState ubsan_halts.ZlibSpec.zmodel.InflateFast
  ubsan_halts.ZlibSpec.zmodel.InflateArms ubsan_halts.ZlibSpec.zmodel.Inflate ubsan_halts.ZlibSpec.zmodel.HarnessFacts
  Core.ZlibSpec.zmodel.InflatePHead Core.ZlibSpec.zmodel.InflateCall Core.ZlibSpec.zmodel.InflateWbFrame.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZlibSpec.zmodel.InflateLeave.
Local Open Scope Z_scope.

Lemma fast_window : forall w, is_window (w_s (inflate_fast w)) = is_window (w_s w).
Proof.
  intros [s c r]. unfold inflate_fast. cbv zeta. cbn [w_s w_c w_r].
  destruct (iterZ _ _ _ _) as [f [[mode [msg|]]|]]; reflexivity.
Qed.

Section Wl.
  Variable L : Z.
  Definition WLS (s : inflate_state) : Prop := arr_len (is_window s) = L.

  Lemma kp_crc_input_wl : forall n, kp WLS (crc_input n). Proof. intros n [s c r] H. exact H. Qed.

  Lemma kp_fast_wl : kp WLS (amodify (fun w => LOAD (inflate_fast (RESTORE w)))).
  Proof.
    apply kp_amodify. intros w Hw. unfold WLS in *.
    change (w_s (LOAD (inflate_fast (RESTORE w)))) with (w_s (inflate_fast (RESTORE w))).
    rewrite fast_window. destruct w as [s c r]. exact Hw.
  Qed.
End Wl.

Ltac cbwl := cbn [is_window iset_mode iset_last iset_wrap iset_havedict iset_flags iset_dmax iset_check
  iset_total iset_head iset_wbits iset_wsize iset_whave iset_wnext iset_window iset_window_blk iset_hold iset_bits
  iset_length iset_offset iset_extra iset_lencode iset_distcode iset_lenbits iset_distbits iset_ncode iset_nlen
  iset_ndist iset_have iset_next iset_lens iset_work iset_codes iset_sane iset_back iset_was iset_self_blk] in *.

Ltac wl_us := let s := fresh "s" in let Hs := fresh "Hs" in intros s Hs; unfold WLS in Hs |- *; cbv beta;
  repeat match goal with |- context [match ?e with pair _ _ => _ end] => destruct e end;
  cbwl; exact Hs.

Section Arms.
  Variable iv : ivariant.
  Variable flush : Z.
  Variable L : Z.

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
    | |- kp _ (us _) => apply kp_us; wl_us
    | |- kp _ PULLBYTE => apply kp_PULLBYTE
    | |- kp _ (NEEDBITS_k _ _) => apply kp_NEEDBITS_k
    | |- kp _ (DECODE_k _ _ _ _) => apply kp_DECODE_k
    | |- kp _ (crc_input _) => apply kp_crc_input_wl
    | |- kp _ (amodify (fun w => LOAD (inflate_fast (RESTORE w)))) => apply kp_fast_wl
    | |- kp _ (amodify RESTORE) => apply kp_amodify; intros [? ? ?] ?; assumption
    | |- kp _ (fun w => _) => let w := fresh "w" in let Hw := fresh "Hw" in intros w Hw; destruct w; cbv beta;
                              cbn [w_s w_c w_r] in Hw |- *;
                              repeat match goal with |- context [match ?e with pair _ _ => _ end] =>
                                       lazymatch e with pair _ _ => fail | _ => destruct e end end;
                              cbn [rkp w_s wset_s wset_c wset_r]; first [exact Hw | (unfold WLS in *; cbwl; exact Hw)]
    | |- kp _ _ => progress unfold NEEDBITS, HOLD, BITS, DROPBITS, INITBITS, BYTEBITS, set_mode, set_msg, go_bad,
                    set_adler_check, CRC2, CRC4, DECODE1, DECODE2, aux, set_back, add_back, set_lens, lens_repeat; kp_t
    | |- kp _ _ => progress cbv zeta; kp_t
    end.

  Lemma kp_lenlens_while1_wl : forall k, kp (WLS L) (lenlens_while1 k).
  Proof. induction k as [|k IH]; cbn [lenlens_while1]; kp_t. Qed.
  Lemma kp_lenlens_while2_wl : forall k, kp (WLS L) (lenlens_while2 k).
  Proof. induction k as [|k IH]; cbn [lenlens_while2]; kp_t. Qed.
  Lemma kp_codelens_body_wl : kp (WLS L) codelens_body.
  Proof. unfold codelens_body. kp_t. Qed.
  Lemma kp_codelens_while_wl : forall k, kp (WLS L) (codelens_while k).
  Proof. pose proof kp_codelens_body_wl. induction k as [|k IH]; cbn [codelens_while]; kp_t. Qed.

  Lemma kp_dispatch_wl : kp (WLS L) (dispatch iv flush).
  Proof.
    pose proof (kp_lenlens_while1_wl 19) as W1. pose proof (kp_lenlens_while2_wl 19) as W2.
    pose proof (kp_codelens_while_wl 321) as W3.
    unfold dispatch. apply kp_gs_id; intros s. cbv zeta.
    repeat (apply kp_ifd; intros _).
    all: unfold arm_HEAD, arm_FLAGS, arm_TIME, arm_OS, arm_EXLEN, arm_EXTRA, arm_NAME, arm_COMMENT, arm_HCRC, name_like,
           arm_DICTID, arm_DICT, arm_TYPE, arm_TYPEDO, arm_STORED, arm_COPY_, arm_COPY, arm_TABLE, arm_LENLENS, arm_CODELENS,
           arm_LEN_, arm_LEN, arm_LENEXT, arm_DIST, arm_DISTEXT, arm_MATCH, arm_LIT, arm_CHECK, arm_LENGTH, arm_DONE,
           arm_BAD, arm_MEM, arm_SYNC.
    all: kp_t.
  Qed.
End Arms.

Lemma inf_loop_wl : forall iv flush L w, WLS L (w_s w) -> WLS L (w_s (snd (inf_loop iv flush w))).
Proof.
  intros iv flush L w Hw. unfold inf_loop.
  apply (iterZ_inv (fun w => WLS L (w_s w)) (fun p => WLS L (w_s (snd p)))); [| intros a Ha; exact Ha| exact Hw].
  intros a Ha. pose proof (kp_dispatch_wl iv flush L a Ha) as X.
  destruct (dispatch iv flush a) as [u a'|a'|rc a']; exact X.
Qed.

Lemma uw_core_len : forall s src e c, arr_len (is_window (uw_core s src e c)) = arr_len (is_window s).
Proof.
  intros s src e c. unfold uw_core. cbv zeta.
  destruct (is_wsize s =? 0);
  repeat match goal with |- context [if ?b then _ else _] => destruct b end;
  cbwl; rewrite ?arr_len_blit; reflexivity.
Qed.

(** the leave without a grant: the window is blitted into, or the stream goes to MEM *)
Lemma leave_wl_none : forall L flush s c r, WLS L s -> WLS L (fst (fst (inf_leave_p None flush (mkW s c r)))).
Proof.
  intros L flush s c r H. unfold WLS in *.
  unfold inf_leave_p. rewrite RESTORE_eq. cbn [w_s w_c w_r].
  set (sR := iset_bits (iset_hold s (ir_hold r)) (ir_bits r)).
  assert (HR : arr_len (is_window sR) = L) by (unfold sR; cbwl; exact H). clearbody sR.
  assert (KT : forall t c' r', arr_len (is_window t) = L -> arr_len (is_window (fst (leave_tail flush t c' r'))) = L).
  { intros t c' r' Ht. rewrite InflateCall.leave_tail_fstW. cbv zeta. destruct (_ && _); cbwl; exact Ht. }
  destruct (leave_need flush sR (cRest c r) r); [destruct (is_window_blk sR) |]; cbn [fst].
  - apply KT. rewrite uw_core_len. exact HR.
  - cbwl. exact HR.
  - apply KT. exact HR.
Qed.

Theorem inflate_p_wl_none : forall iv s zc flush,
  arr_len (is_window (fst (fst (inflate_p iv None s zc flush)))) = arr_len (is_window s).
Proof.
  intros iv s zc flush. destruct (inflateStateCheck s) eqn:Hc.
  - unfold inflate_p. rewrite Hc. reflexivity.
  - rewrite (inflate_p_entry iv None s zc flush Hc).
    assert (E0 : WLS (arr_len (is_window s)) (w_s (wentry (sent s) (icall_of_zcall zc)))).
    { unfold WLS, sent. unfold wentry, LOAD. cbn [w_s wset_r wset_s].
      destruct (is_mode s =? TYPE); cbwl; reflexivity. }
    pose proof (inf_loop_wl iv flush (arr_len (is_window s)) _ E0) as X.
    destruct (inf_loop iv flush _) as [[|rc] [s' c' r']]; cbn [snd w_s] in X |- *.
    + exact (leave_wl_none _ flush s' c' r' X).
    + exact X.
Qed.
