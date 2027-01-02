(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*                           (round B of the 1.4 top, TrArms route P,           s3): rt14 REPLACE; the proof meets
   the 1.4 HEAD arm of rt14 spec/zmodel/InflateArms (the window-size check before the wbits store).  Edits marked [14]. *)
(** * ZL2.Z2WbAsk — at ivar_ref, a window ask is 1 to 32768 bytes (pc-inflate,           ;       , for the junk
    relation RI of               's M1).

    The zlib HEAD stores the header's window size (up to 23) before its range check, which then goes to BAD; so
    "wbits <= 15" fails only at BAD. [WBQ s]: wbits in 0..15 or mode BAD, and no window block means wsize 0.
    - [trip_wbq]: a trip keeps WBQ. BAD's trip leaves at once; from wbits 0..15 every arm but HEAD keeps it (kp, the
      tactic of spec/zmodel/InflateWbFrame as in ZL2/I3bOffS), and HEAD's store is followed by the check that sends a
      size over 15 to BAD ([ht_HEAD], with the read of the state linked to the state it reads).
    - [loop_wbq], [inflate_p_wbq]: the loop and the call keep WBQ.
    - [ask_bound]: an ask happens with no window block, so wsize 0, so below BAD (HarnessFacts.leave_need), so wbits
      0..15: the size 2^wbits is 1 to 32768. *)

From Stdlib Require Import ZArith Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.Prog
  ubsan_halts.ZlibSpec.zmodel.ZIface ubsan_halts.ZlibSpec.zmodel.InflateState ubsan_halts.ZlibSpec.zmodel.InflateFast
  ubsan_halts.ZlibSpec.zmodel.InflateArms ubsan_halts.ZlibSpec.zmodel.Inflate ubsan_halts.ZlibSpec.zmodel.HarnessFacts
  Core.ZlibSpec.zmodel.InflatePHead Core.ZlibSpec.zmodel.InflateCall Core.ZlibSpec.zmodel.InflateWbFrame.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.R2.ZSem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.I3bOffS.
Local Open Scope Z_scope.
Local Open Scope am_scope.

Definition WZ (s : inflate_state) : Prop := is_window_blk s = None -> is_wsize s = 0.
Definition Q0 (s : inflate_state) : Prop := (0 <= is_wbits s <= 15) /\ WZ s.
Definition WBQ (s : inflate_state) : Prop := (0 <= is_wbits s <= 15 \/ is_mode s = BAD) /\ WZ s.

Lemma Q0_WBQ : forall s, Q0 s -> WBQ s.
Proof. intros s [A B]. split; [left; exact A | exact B]. Qed.

Ltac cbq := cbn [is_wbits is_window_blk is_wsize is_mode iset_mode iset_last iset_wrap iset_havedict iset_flags
  iset_dmax iset_check iset_total iset_head iset_wbits iset_wsize iset_whave iset_wnext iset_window iset_window_blk
  iset_hold iset_bits iset_length iset_offset iset_extra iset_lencode iset_distcode iset_lenbits iset_distbits
  iset_ncode iset_nlen iset_ndist iset_have iset_next iset_lens iset_work iset_codes iset_sane iset_back iset_was
  iset_self_blk].

Ltac q0_us := let s := fresh "s" in let Hs := fresh "Hs" in intros s Hs; unfold Q0, WZ in Hs |- *; cbv beta;
  repeat match goal with |- context [match ?e with pair _ _ => _ end] => destruct e end;
  try unfold fixedtables; cbq; first [exact Hs | (destruct Hs as [H1 H2]; split; [lia | exact H2])].
Ltac q0_goal Hw := unfold Q0, WZ in Hw |- *; try unfold fixedtables; cbq; exact Hw.

Lemma fast_keeps2 : forall w, is_window_blk (w_s (inflate_fast w)) = is_window_blk (w_s w)
  /\ is_wsize (w_s (inflate_fast w)) = is_wsize (w_s w) /\ is_wbits (w_s (inflate_fast w)) = is_wbits (w_s w).
Proof.
  intros [s c r]. unfold inflate_fast. cbv zeta. cbn [w_s w_c w_r].
  destruct (iterZ _ _ _ _) as [f [[mode [msg|]]|]]; repeat split; reflexivity.
Qed.

Lemma kpq_fast : kp Q0 (amodify (fun w => LOAD (inflate_fast (RESTORE w)))).
Proof.
  apply kp_amodify. intros w [Hb Hw]. unfold Q0, WZ in *.
  change (w_s (LOAD (inflate_fast (RESTORE w)))) with (w_s (inflate_fast (RESTORE w))).
  destruct (fast_keeps2 (RESTORE w)) as (K1 & K2 & K3). rewrite K1, K2, K3.
  destruct w as [s c r]. cbn [RESTORE w_s w_c w_r]. cbq. split; [exact Hb | exact Hw].
Qed.

(* InflateWbFrame's kp_t, for Q0 *)
Ltac kpq := first [assumption | kpq0]
with kpq0 :=
  lazymatch goal with
  | |- kp _ (abind (gs (fun s => s)) _) => apply kp_gs_id; intros ?; kpq
  | |- kp _ (abind aget _) => apply kp_aget; intros ?; kpq
  | |- kp _ (abind _ _) => apply kp_bind; [kpq | intros ?; kpq]
  | |- kp _ (if _ then _ else _) => apply kp_ifd; let E := fresh "E" in intros E; kpq
  | |- kp _ (match ?e with pair _ _ => _ end) => destruct e; kpq
  | |- kp _ (match ?e with Some _ => _ | None => _ end) => destruct e; kpq
  | |- kp _ (aret _) => apply kp_ret
  | |- kp _ aleave => apply kp_leave
  | |- kp _ (areturn _) => apply kp_return
  | |- kp _ (gr _) => apply kp_gr
  | |- kp _ (ur _) => apply kp_ur
  | |- kp _ (uc _) => apply kp_uc
  | |- kp _ (gs _) => apply kp_gs
  | |- kp _ (us _) => apply kp_us; q0_us
  | |- kp _ PULLBYTE => apply kp_PULLBYTE
  | |- kp _ (NEEDBITS_k _ _) => apply kp_NEEDBITS_k
  | |- kp _ (DECODE_k _ _ _ _) => apply kp_DECODE_k
  | |- kp _ (crc_input _) => let w := fresh "w" in let Hw := fresh "Hw" in
                             intros w Hw; destruct w; unfold crc_input; cbn [rkp w_s wset_s] in Hw |- *; q0_goal Hw
  | |- kp _ (amodify RESTORE) => apply kp_amodify; intros [? ? ?] ?; assumption
  | |- kp _ (amodify (fun w => LOAD (inflate_fast (RESTORE w)))) => exact kpq_fast
  | |- kp _ (fun w => _) => let w := fresh "w" in let Hw := fresh "Hw" in intros w Hw; destruct w; cbv beta;
                            cbn [w_s w_c w_r] in Hw |- *;
                            repeat match goal with |- context [match ?e with pair _ _ => _ end] =>
                                     lazymatch e with pair _ _ => fail | _ => destruct e end end;
                            cbn [rkp w_s wset_s wset_c wset_r]; first [exact Hw | q0_goal Hw]
  | |- kp _ _ => progress unfold NEEDBITS, HOLD, BITS, DROPBITS, INITBITS, BYTEBITS, set_mode, set_msg, go_bad,
                  set_adler_check, CRC2, CRC4, DECODE1, DECODE2, aux, set_back, add_back, set_lens, lens_repeat; kpq
  | |- kp _ _ => progress cbv zeta; kpq
  end.

(** ** HEAD *)

Lemma ht_gs_link : forall {B} (P QR QL : inflate_state -> Prop) (k : inflate_state -> AM B),
  (forall s, ht (fun st => P st /\ st = s) QR QL (k s)) -> ht P QR QL (abind (gs (fun s => s)) k).
Proof. intros B P QR QL k Hk w Hw. unfold abind, gs. exact (Hk (w_s w) w (conj Hw eq_refl)). Qed.

Lemma ht_pre : forall {A} (P P' QR QL : inflate_state -> Prop) (m : AM A),
  (forall s, P' s -> P s) -> ht P QR QL m -> ht P' QR QL m.
Proof. intros A P P' QR QL m HP H w Hw. exact (H w (HP _ Hw)). Qed.

Lemma ht_BITS : forall {B} (P QR QL : inflate_state -> Prop) n (k : Z -> AM B),
  (forall v, 0 <= v -> ht P QR QL (k v)) -> ht P QR QL (abind (BITS n) k).
Proof.
  intros B P QR QL n k Hk w Hw. unfold abind, BITS, gr. apply Hk; [|exact Hw].
  unfold BITSv, wrap32. apply Z.land_nonneg. left. apply Z.land_nonneg. right. lia.
Qed.

Lemma ht_go_bad : forall (P : inflate_state -> Prop) m, (forall s, P s -> WZ s) -> ht P WBQ WBQ (go_bad m).
Proof.
  intros P m HP [s c r] Hw. unfold go_bad, set_msg, set_mode. cbn. split; [right; reflexivity|].
  pose proof (HP s Hw) as Z. unfold WZ in *. cbq. exact Z.
Qed.

Ltac htq_kp := apply ht_kp; [kpq | exact Q0_WBQ | exact Q0_WBQ].

Lemma ht_HEAD : ht Q0 WBQ WBQ (arm_HEAD ivar_ref).
Proof.
  unfold arm_HEAD. apply ht_gs_id; intros s0.
  apply ht_ifd; intros E0; [htq_kp|].
  apply ht_bind_kp; [kpq | intros _ | exact Q0_WBQ].
  apply ht_bind_kp; [kpq | intros hold | exact Q0_WBQ].
  apply ht_ifd; intros E1; [htq_kp|].
  apply ht_BITS; intros b8 _.
  apply ht_ifd; intros E2; [htq_kp|].
  apply ht_BITS; intros b4 _.
  apply ht_ifd; intros E3; [htq_kp|].
  apply ht_bind_kp; [kpq | intros _ | exact Q0_WBQ].
  apply ht_BITS; intros len0 Hlen0.
  cbv zeta. change (iv_16 ivar_ref) with false. cbv iota.
  (* [14]                           (route P): zlib 1.4 checks the window size first (a size over 15 goes to BAD) and
     stores wbits := len only after it, so the store writes a size 8..15 *)
  apply ht_gs_link; intros s1.
  apply ht_ifd; intros E6.
  - apply ht_go_bad. intros s [[_ Z] _]; exact Z.
  - apply (ht_bind _ Q0).
    + apply ht_ifd; intros E5.
      * intros [s c r] [[_ Z] _]. cbn. unfold Q0. split; [| unfold WZ in *; cbq; exact Z].
        apply orb_false_iff in E6 as [E6a _]. apply Z.ltb_ge in E6a. cbq. lia.
      * intros w [Hw _]. cbn. exact Hw.
    + intros _. htq_kp.
Qed.

(** ** The other arms keep Q0 *)

Section Arms.
  Variable fl : Z.

  Lemma kpq_lenlens_while1 : forall k, kp Q0 (lenlens_while1 k).
  Proof. induction k as [|k IH]; cbn [lenlens_while1]; kpq. Qed.
  Lemma kpq_lenlens_while2 : forall k, kp Q0 (lenlens_while2 k).
  Proof. induction k as [|k IH]; cbn [lenlens_while2]; kpq. Qed.
  Lemma kpq_codelens_body : kp Q0 codelens_body.
  Proof. unfold codelens_body. kpq. Qed.
  Lemma kpq_codelens_while : forall k, kp Q0 (codelens_while k).
  Proof. pose proof kpq_codelens_body. induction k as [|k IH]; cbn [codelens_while]; kpq. Qed.

  Lemma kpq_MATCH : kp Q0 (arm_MATCH ivar_ref).
  Proof. unfold arm_MATCH. kpq. Qed.
  Lemma kpq_DISTEXT : kp Q0 (arm_DISTEXT ivar_ref).
  Proof. pose proof kpq_MATCH. unfold arm_DISTEXT. kpq. Qed.
  Lemma kpq_DIST : kp Q0 (arm_DIST ivar_ref).
  Proof. pose proof kpq_DISTEXT. unfold arm_DIST. kpq. Qed.
  Lemma kpq_LENEXT : kp Q0 (arm_LENEXT ivar_ref).
  Proof. pose proof kpq_DIST. unfold arm_LENEXT. kpq. Qed.
  Lemma kpq_LEN : kp Q0 (arm_LEN ivar_ref).
  Proof. pose proof kpq_LENEXT. unfold arm_LEN. kpq. Qed.
  Lemma kpq_LEN_ : kp Q0 (arm_LEN_ ivar_ref).
  Proof. pose proof kpq_LEN. unfold arm_LEN_. kpq. Qed.
  Lemma kpq_CODELENS : kp Q0 (arm_CODELENS ivar_ref fl).
  Proof. pose proof kpq_LEN_. pose proof (kpq_codelens_while 321). unfold arm_CODELENS. kpq. Qed.
  Lemma kpq_LENLENS : kp Q0 (arm_LENLENS ivar_ref fl).
  Proof.
    pose proof kpq_CODELENS. pose proof (kpq_lenlens_while1 19). pose proof (kpq_lenlens_while2 19).
    unfold arm_LENLENS. kpq.
  Qed.
  Lemma kpq_TABLE : kp Q0 (arm_TABLE ivar_ref fl).
  Proof. pose proof kpq_LENLENS. unfold arm_TABLE. kpq. Qed.
  Lemma kpq_HCRC : kp Q0 arm_HCRC.
  Proof. unfold arm_HCRC. kpq. Qed.
  Lemma kpq_COMMENT : kp Q0 arm_COMMENT.
  Proof. pose proof kpq_HCRC. unfold arm_COMMENT, name_like. kpq. Qed.
  Lemma kpq_NAME : kp Q0 arm_NAME.
  Proof. pose proof kpq_COMMENT. unfold arm_NAME, name_like. kpq. Qed.
  Lemma kpq_EXTRA : kp Q0 arm_EXTRA.
  Proof. pose proof kpq_NAME. unfold arm_EXTRA. kpq. Qed.
  Lemma kpq_EXLEN : kp Q0 arm_EXLEN.
  Proof. pose proof kpq_EXTRA. unfold arm_EXLEN. kpq. Qed.
  Lemma kpq_OS : kp Q0 arm_OS.
  Proof. pose proof kpq_EXLEN. unfold arm_OS. kpq. Qed.
  Lemma kpq_TIME : kp Q0 arm_TIME.
  Proof. pose proof kpq_OS. unfold arm_TIME. kpq. Qed.
  Lemma kpq_FLAGS : kp Q0 arm_FLAGS.
  Proof. pose proof kpq_TIME. unfold arm_FLAGS. kpq. Qed.
  Lemma kpq_TYPEDO : kp Q0 (arm_TYPEDO ivar_ref fl).
  Proof. unfold arm_TYPEDO. kpq. Qed.
  Lemma kpq_TYPE : kp Q0 (arm_TYPE ivar_ref fl).
  Proof. pose proof kpq_TYPEDO. unfold arm_TYPE. kpq. Qed.
  Lemma kpq_DICT : kp Q0 (arm_DICT ivar_ref fl).
  Proof. pose proof kpq_TYPE. unfold arm_DICT. kpq. Qed.
  Lemma kpq_DICTID : kp Q0 (arm_DICTID ivar_ref fl).
  Proof. pose proof kpq_DICT. unfold arm_DICTID. kpq. Qed.
  Lemma kpq_COPY : kp Q0 arm_COPY.
  Proof. unfold arm_COPY. kpq. Qed.
  Lemma kpq_COPY_ : kp Q0 arm_COPY_.
  Proof. pose proof kpq_COPY. unfold arm_COPY_. kpq. Qed.
  Lemma kpq_STORED : kp Q0 (arm_STORED ivar_ref fl).
  Proof. pose proof kpq_COPY_. unfold arm_STORED. kpq. Qed.
  Lemma kpq_LIT : kp Q0 arm_LIT.
  Proof. unfold arm_LIT. kpq. Qed.
  Lemma kpq_DONE : kp Q0 arm_DONE.
  Proof. unfold arm_DONE. kpq. Qed.
  Lemma kpq_LENGTH : kp Q0 arm_LENGTH.
  Proof. pose proof kpq_DONE. unfold arm_LENGTH. kpq. Qed.
  Lemma kpq_CHECK : kp Q0 arm_CHECK.
  Proof. pose proof kpq_LENGTH. unfold arm_CHECK. kpq. Qed.
  Lemma kpq_MEM : kp Q0 arm_MEM.
  Proof. unfold arm_MEM. kpq. Qed.
  Lemma kpq_SYNC : kp Q0 arm_SYNC.
  Proof. unfold arm_SYNC. kpq. Qed.
  Lemma kpq_BAD : kp Q0 arm_BAD.
  Proof. unfold arm_BAD. kpq. Qed.
End Arms.

(** ** One trip, the loop *)

Ltac arm_case_q fl w HQ :=
  first
  [ exact (ht_HEAD w HQ)
  | exact (ht_kp _ _ _ _ (kpq_FLAGS) Q0_WBQ Q0_WBQ w HQ) | exact (ht_kp _ _ _ _ (kpq_TIME) Q0_WBQ Q0_WBQ w HQ)
  | exact (ht_kp _ _ _ _ (kpq_OS) Q0_WBQ Q0_WBQ w HQ) | exact (ht_kp _ _ _ _ (kpq_EXLEN) Q0_WBQ Q0_WBQ w HQ)
  | exact (ht_kp _ _ _ _ (kpq_EXTRA) Q0_WBQ Q0_WBQ w HQ) | exact (ht_kp _ _ _ _ (kpq_NAME) Q0_WBQ Q0_WBQ w HQ)
  | exact (ht_kp _ _ _ _ (kpq_COMMENT) Q0_WBQ Q0_WBQ w HQ) | exact (ht_kp _ _ _ _ (kpq_HCRC) Q0_WBQ Q0_WBQ w HQ)
  | exact (ht_kp _ _ _ _ (kpq_DICTID fl) Q0_WBQ Q0_WBQ w HQ) | exact (ht_kp _ _ _ _ (kpq_DICT fl) Q0_WBQ Q0_WBQ w HQ)
  | exact (ht_kp _ _ _ _ (kpq_TYPE fl) Q0_WBQ Q0_WBQ w HQ) | exact (ht_kp _ _ _ _ (kpq_TYPEDO fl) Q0_WBQ Q0_WBQ w HQ)
  | exact (ht_kp _ _ _ _ (kpq_STORED fl) Q0_WBQ Q0_WBQ w HQ) | exact (ht_kp _ _ _ _ (kpq_COPY_) Q0_WBQ Q0_WBQ w HQ)
  | exact (ht_kp _ _ _ _ (kpq_COPY) Q0_WBQ Q0_WBQ w HQ) | exact (ht_kp _ _ _ _ (kpq_TABLE fl) Q0_WBQ Q0_WBQ w HQ)
  | exact (ht_kp _ _ _ _ (kpq_LENLENS fl) Q0_WBQ Q0_WBQ w HQ)
  | exact (ht_kp _ _ _ _ (kpq_CODELENS fl) Q0_WBQ Q0_WBQ w HQ)
  | exact (ht_kp _ _ _ _ (kpq_LEN_) Q0_WBQ Q0_WBQ w HQ) | exact (ht_kp _ _ _ _ (kpq_LEN) Q0_WBQ Q0_WBQ w HQ)
  | exact (ht_kp _ _ _ _ (kpq_LENEXT) Q0_WBQ Q0_WBQ w HQ) | exact (ht_kp _ _ _ _ (kpq_DIST) Q0_WBQ Q0_WBQ w HQ)
  | exact (ht_kp _ _ _ _ (kpq_DISTEXT) Q0_WBQ Q0_WBQ w HQ) | exact (ht_kp _ _ _ _ (kpq_MATCH) Q0_WBQ Q0_WBQ w HQ)
  | exact (ht_kp _ _ _ _ (kpq_LIT) Q0_WBQ Q0_WBQ w HQ) | exact (ht_kp _ _ _ _ (kpq_CHECK) Q0_WBQ Q0_WBQ w HQ)
  | exact (ht_kp _ _ _ _ (kpq_LENGTH) Q0_WBQ Q0_WBQ w HQ) | exact (ht_kp _ _ _ _ (kpq_DONE) Q0_WBQ Q0_WBQ w HQ)
  | exact (ht_kp _ _ _ _ (kpq_BAD) Q0_WBQ Q0_WBQ w HQ) | exact (ht_kp _ _ _ _ (kpq_MEM) Q0_WBQ Q0_WBQ w HQ)
  | exact (ht_kp _ _ _ _ (kpq_SYNC) Q0_WBQ Q0_WBQ w HQ) ].

Lemma trip_wbq : forall fl w, WBQ (w_s w) -> rk2 WBQ WBQ (dispatch ivar_ref fl w).
Proof.
  intros fl w [[Hq | Hb] Z].
  - assert (HQ : Q0 (w_s w)) by (split; assumption).
    unfold dispatch, abind, gs. cbv beta iota zeta.
    repeat match goal with
    | |- rk2 _ _ ((if is_mode (w_s w) =? ?X then _ else _) w) =>
        let E := fresh "E" in destruct (Z.eqb_spec (is_mode (w_s w)) X) as [E|E]; [arm_case_q fl w HQ|]
    end.
    arm_case_q fl w HQ.
  - unfold dispatch, abind, gs. cbv beta iota zeta. rewrite Hb.
    cbv [HEAD FLAGS TIME OS EXLEN EXTRA NAME COMMENT HCRC DICTID DICT TYPE TYPEDO STORED COPY_ COPY TABLE LENLENS
         CODELENS LEN_ LEN LENEXT DIST DISTEXT MATCH LIT CHECK LENGTH DONE BAD MEM].
    cbn [Z.eqb Pos.eqb]. destruct w as [s c r]. unfold arm_BAD, ur, abind, aleave. cbn.
    split; [right; exact Hb | exact Z].
Qed.

Lemma loop_wbq : forall fl w, WBQ (w_s w) -> WBQ (w_s (snd (inf_loop ivar_ref fl w))).
Proof.
  intros fl w Hw. unfold inf_loop.
  apply (iterZ_inv (fun w => WBQ (w_s w)) (fun p => WBQ (w_s (snd p)))); [| intros a Ha; exact Ha | exact Hw].
  intros a Ha. pose proof (trip_wbq fl a Ha) as X.
  destruct (dispatch ivar_ref fl a) as [u a'|a'|rc a']; exact X.
Qed.

(** ** The leave and the call *)

Lemma leave_tail_keeps : forall fl s c r,
  is_mode (fst (leave_tail fl s c r)) = is_mode s /\ is_wbits (fst (leave_tail fl s c r)) = is_wbits s
  /\ is_window_blk (fst (leave_tail fl s c r)) = is_window_blk s /\ is_wsize (fst (leave_tail fl s c r)) = is_wsize s.
Proof.
  intros fl s c r. unfold leave_tail. cbv zeta.
  destruct (negb (Z.land (is_wrap (iset_total s (wrap64 (is_total s + wrap32 (ir_out r - ic_avail_out c))))) 4 =? 0)
            && negb (wrap32 (ir_out r - ic_avail_out c) =? 0)); repeat split; reflexivity.
Qed.

Lemma uw_core_keeps : forall s src e c,
  is_mode (uw_core s src e c) = is_mode s /\ is_wbits (uw_core s src e c) = is_wbits s
  /\ is_window_blk (uw_core s src e c) = is_window_blk s.
Proof.
  intros s src e c. unfold uw_core. cbv zeta.
  destruct (is_wsize s =? 0);
    repeat match goal with |- context [if ?b then _ else _] => destruct b end; repeat split; reflexivity.
Qed.

Lemma wentry_wbq : forall s c, WBQ s -> WBQ (w_s (wentry (sent s) c)).
Proof.
  intros s c [Hq Z]. unfold wentry, LOAD, sent. cbn [w_s wset_r].
  destruct (is_mode s =? TYPE) eqn:ET.
  - apply Z.eqb_eq in ET. destruct Hq as [Hq | Hb]; [| rewrite Hb in ET; discriminate ET].
    unfold WBQ, WZ in *. cbq. split; [left; exact Hq | exact Z].
  - split; assumption.
Qed.

Lemma leave_asks : forall fl w n, WBQ (w_s w) -> snd (inf_leave_p None fl w) = Some n ->
  0 <= is_wbits (w_s w) <= 15 /\ is_window_blk (w_s w) = None /\ n = mul32 (shl32 1 (is_wbits (w_s w))) 1.
Proof.
  intros fl [ws wc wr] n [Hq Z] H. unfold inf_leave_p in H. cbv zeta in H. cbn [RESTORE w_s w_c w_r] in H |- *.
  set (s := iset_bits (iset_hold ws (ir_hold wr)) (ir_bits wr)) in H.
  set (c := icset_avail_in (icset_next_in (icset_avail_out (icset_next_out wc (ir_put wr)) (ir_left wr))
              (ir_next wr)) (ir_have wr)) in H.
  assert (Es : is_wbits s = is_wbits ws /\ is_window_blk s = is_window_blk ws /\ is_wsize s = is_wsize ws
               /\ is_mode s = is_mode ws) by (unfold s; cbq; repeat split).
  clearbody s c. destruct Es as (E1 & E2 & E3 & E4).
  destruct (leave_need fl s c wr) eqn:LN; [| discriminate H].
  rewrite E2, E1 in H. cbn [w_s] in Hq, Z |- *.
  destruct (is_window_blk ws) eqn:WB; [discriminate H|].
  cbn [snd] in H. injection H as <-.
  unfold WZ in Z. pose proof (Z WB) as W0.
  unfold leave_need in LN. rewrite E3, W0 in LN. cbn [Z.eqb negb orb] in LN.
  apply andb_true_iff in LN as [LN _]. apply andb_true_iff in LN as [_ LN]. apply Z.ltb_lt in LN. rewrite E4 in LN.
  destruct Hq as [Hq | Hb]; [| rewrite Hb in LN; lia].
  split; [exact Hq|]. split; reflexivity.
Qed.

Theorem ask_bound : forall s zc fl n, WBQ s -> snd (inflate_p ivar_ref None s zc fl) = Some n -> 1 <= n <= 32768.
Proof.
  intros s zc fl n Hs H. destruct (inflateStateCheck s) eqn:Hc.
  - unfold inflate_p in H. rewrite Hc in H. discriminate H.
  - rewrite (inflate_p_entry ivar_ref None s zc fl Hc) in H.
    pose proof (loop_wbq fl _ (wentry_wbq s (icall_of_zcall zc) Hs)) as X.
    destruct (inf_loop ivar_ref fl _) as [[|rc] w']; cbn [snd] in X, H; [| discriminate H].
    destruct (leave_asks fl w' n X H) as (Hb & _ & ->).
    unfold mul32, shl32, wrap32. rewrite Z.mul_1_r, <- Z.land_assoc, Z.land_diag.
    change 4294967295 with (Z.ones 32). rewrite Z.land_ones by lia. rewrite Z.shiftl_1_l.
    rewrite Z.mod_small by (split; [apply Z.pow_nonneg; lia | apply Z.pow_lt_mono_r; lia]).
    split; [apply (Z.pow_le_mono_r 2 0); lia | change 32768 with (2 ^ 15); apply Z.pow_le_mono_r; lia].
Qed.

(** The leave keeps WBQ: no window block means wsize 0, so a leave that needs the window and gets none is below
    BAD, at wbits 0..15. *)
Lemma leave_wbq : forall ans fl w, WBQ (w_s w) -> WBQ (fst (fst (inf_leave_p ans fl w))).
Proof.
  intros ans fl [ws wc wr] [Hq Z]. unfold inf_leave_p. cbv zeta. cbn [RESTORE w_s w_c w_r].
  set (s := iset_bits (iset_hold ws (ir_hold wr)) (ir_bits wr)).
  set (c := icset_avail_in (icset_next_in (icset_avail_out (icset_next_out wc (ir_put wr)) (ir_left wr))
              (ir_next wr)) (ir_have wr)).
  assert (Hs : WBQ s) by (unfold s, WBQ, WZ in *; cbq; split; [exact Hq | exact Z]).
  clearbody s c. clear Hq Z. destruct Hs as [Hq Z].
  destruct (leave_need fl s c wr) eqn:LN.
  - destruct (is_window_blk s) as [b0|] eqn:WB.
    + cbn [fst]. set (s1 := uw_core s (ic_outbuf c) (ic_next_out c) (wrap32 (ir_out wr - ic_avail_out c))).
      destruct (uw_core_keeps s (ic_outbuf c) (ic_next_out c) (wrap32 (ir_out wr - ic_avail_out c))) as (U1 & U2 & U3).
      fold s1 in U1, U2, U3.
      destruct (leave_tail_keeps fl s1 c wr) as (K1 & K2 & K3 & K4).
      split; [rewrite K2, U2; destruct Hq as [Hq | Hb]; [left; exact Hq | right; rewrite K1, U1; exact Hb]|].
      unfold WZ. rewrite K3, U3, WB. discriminate.
    + unfold WZ in Z. pose proof (Z WB) as W0.
      assert (HB : is_mode s < BAD).
      { unfold leave_need in LN. rewrite W0 in LN. cbn [Z.eqb negb orb] in LN.
        apply andb_true_iff in LN as [LN _]. apply andb_true_iff in LN as [_ LN]. apply Z.ltb_lt in LN. exact LN. }
      assert (Hr : 0 <= is_wbits s <= 15) by (destruct Hq as [Hq | Hb]; [exact Hq | rewrite Hb in HB; lia]).
      destruct ans as [[b g]|].
      * cbn [fst]. set (s0 := uw_fresh s b g).
        set (s1 := uw_core s0 (ic_outbuf c) (ic_next_out c) (wrap32 (ir_out wr - ic_avail_out c))).
        destruct (uw_core_keeps s0 (ic_outbuf c) (ic_next_out c) (wrap32 (ir_out wr - ic_avail_out c)))
          as (U1 & U2 & U3).
        fold s1 in U1, U2, U3.
        destruct (leave_tail_keeps fl s1 c wr) as (K1 & K2 & K3 & K4).
        split; [left; rewrite K2, U2; unfold s0, uw_fresh; cbq; exact Hr|].
        unfold WZ. rewrite K3, U3. unfold s0, uw_fresh. cbq. discriminate.
      * cbn [fst]. unfold WBQ, WZ. cbq. split; [left; exact Hr | intros _; exact W0].
  - cbn [fst]. destruct (leave_tail_keeps fl s c wr) as (K1 & K2 & K3 & K4).
    split; [rewrite K2; destruct Hq as [Hq | Hb]; [left; exact Hq | right; rewrite K1; exact Hb]|].
    unfold WZ in *. rewrite K3, K4. exact Z.
Qed.

(** The call keeps WBQ. *)
Theorem inflate_p_wbq : forall ans s zc fl, WBQ s -> WBQ (fst (fst (inflate_p ivar_ref ans s zc fl))).
Proof.
  intros ans s zc fl Hs. destruct (inflateStateCheck s) eqn:Hc.
  - unfold inflate_p. rewrite Hc. exact Hs.
  - rewrite (inflate_p_entry ivar_ref ans s zc fl Hc).
    pose proof (loop_wbq fl _ (wentry_wbq s (icall_of_zcall zc) Hs)) as X.
    destruct (inf_loop ivar_ref fl _) as [[|rc] w']; cbn [snd] in X |- *; [exact (leave_wbq ans fl w' X) | exact X].
Qed.
