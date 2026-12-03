(* U twin of               (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(** * ZL2.I3bOffS — piece (b6) of IH3 (iii), part 2: one trip of the slow machine keeps the offset, or ends in the
    distance arms (pc-inflate,           ;       ).

    Only DIST and DISTEXT write [is_offset]. They run in the tail of LEN (LEN, LENEXT, DIST, DISTEXT, MATCH, then
    LEN when the match is done), and TABLE, LENLENS, CODELENS and LEN_ fall through into LEN. [trip_off]: a trip
    from a state at offset [o] runs to a state at offset [o], or in LENEXT, DIST, DISTEXT, MATCH, BAD, or LEN; it
    leaves or returns at offset [o], or in LENEXT, DIST, DISTEXT, MATCH, BAD (a leave at LEN keeps the offset).
    [trip_off_clean]: from any other mode than those nine, the trip keeps the offset.
    The tool is spec/zmodel/InflateWbFrame's kp (a state predicate kept by an action) with its kp_t tactic, copied
    here for two predicates, and a Hoare form [ht] for the arms whose tail runs the distance arms. *)

From Stdlib Require Import ZArith Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateFast.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateFastU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateArms.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Inflate.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import HarnessFacts.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.HarnessFactsU.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateKpU.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZSem.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZDisp.
Local Open Scope Z_scope.
Local Open Scope am_scope.

(** ** Hoare form *)

Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Definition rk2 {A} (QR QL : inflate_state -> Prop) (r : ares A) : Prop :=
  match r with ARun _ w => QR (w_s w) | ALeave w => QL (w_s w) | ARet _ w => QL (w_s w) end.
Definition ht {A} (P QR QL : inflate_state -> Prop) (m : AM A) : Prop := forall w, P (w_s w) -> rk2 QR QL (m w).

Lemma ht_kp : forall {A} (P QR QL : inflate_state -> Prop) (m : AM A), kp P m ->
  (forall s, P s -> QR s) -> (forall s, P s -> QL s) -> ht P QR QL m.
Proof.
  intros A P QR QL m H HR HL w Hw. pose proof (H w Hw) as X.
  destruct (m w); cbn [rkp rk2] in *; auto.
Qed.

Lemma ht_bind : forall {A B} (P Mid QR QL : inflate_state -> Prop) (m : AM A) (k : A -> AM B),
  ht P Mid QL m -> (forall a, ht Mid QR QL (k a)) -> ht P QR QL (abind m k).
Proof.
  intros A B P Mid QR QL m k Hm Hk w Hw. unfold abind. pose proof (Hm w Hw) as X.
  destruct (m w) as [a w'|w'|rc w']; cbn [rk2] in X |- *; [apply Hk; exact X | exact X | exact X].
Qed.

Lemma ht_bind_kp : forall {A B} (P QR QL : inflate_state -> Prop) (m : AM A) (k : A -> AM B),
  kp P m -> (forall a, ht P QR QL (k a)) -> (forall s, P s -> QL s) -> ht P QR QL (abind m k).
Proof.
  intros A B P QR QL m k Hm Hk HL. apply (ht_bind P P); [|exact Hk].
  apply ht_kp; [exact Hm | intros s H; exact H | exact HL].
Qed.

Lemma ht_ifd : forall {A} (P QR QL : inflate_state -> Prop) (b : bool) (m1 m2 : AM A),
  (b = true -> ht P QR QL m1) -> (b = false -> ht P QR QL m2) -> ht P QR QL (if b then m1 else m2).
Proof. intros A P QR QL [|] m1 m2 H1 H2; [apply H1 | apply H2]; reflexivity. Qed.

Lemma ht_gs_id : forall {B} (P QR QL : inflate_state -> Prop) (k : inflate_state -> AM B),
  (forall s, ht P QR QL (k s)) -> ht P QR QL (abind (gs (fun s => s)) k).
Proof. intros B P QR QL k Hk w H. unfold abind, gs. apply Hk. exact H. Qed.

Lemma ht_weak : forall {A} (P QR QL QR' QL' : inflate_state -> Prop) (m : AM A), ht P QR QL m ->
  (forall s, QR s -> QR' s) -> (forall s, QL s -> QL' s) -> ht P QR' QL' m.
Proof.
  intros A P QR QL QR' QL' m H HR HL w Hw. pose proof (H w Hw) as X.
  destruct (m w); cbn [rk2] in *; auto.
Qed.

(** ** The predicates *)

Definition OFFP (o : Z) (s : inflate_state) : Prop := is_offset s = o.
Definition E4b (s : inflate_state) : bool :=
  (is_mode s =? LENEXT) || (is_mode s =? DIST) || (is_mode s =? DISTEXT) || (is_mode s =? MATCH) || (is_mode s =? BAD).
Definition E4 (s : inflate_state) : Prop := E4b s = true.
Definition QR4 (s : inflate_state) : Prop := E4 s \/ is_mode s = LEN.
Definition QRo (o : Z) (s : inflate_state) : Prop := OFFP o s \/ E4 s \/ is_mode s = LEN.
Definition QLo (o : Z) (s : inflate_state) : Prop := OFFP o s \/ E4 s.

End RtBudS.
Ltac cbo := cbn [is_offset is_mode iset_mode iset_last iset_wrap iset_havedict iset_flags iset_dmax iset_check
  iset_total iset_head iset_wbits iset_wsize iset_whave iset_wnext iset_window iset_window_blk iset_hold iset_bits
  iset_length iset_offset iset_extra iset_lencode iset_distcode iset_lenbits iset_distbits iset_ncode iset_nlen
  iset_ndist iset_have iset_next iset_lens iset_work iset_codes iset_sane iset_back iset_was iset_self_blk].
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

(* the offset: an [us f] step writes no offset *)
End RtBudS.
Ltac off_us := let s := fresh "s" in let Hs := fresh "Hs" in intros s Hs; unfold OFFP in Hs |- *; cbv beta;
  repeat match goal with |- context [match ?e with pair _ _ => _ end] => destruct e end;
  try unfold fixedtables; cbo; exact Hs.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.
End RtBudS.
Ltac off_goal Hw := unfold OFFP in Hw |- *; try unfold fixedtables; cbo; exact Hw.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

(* the distance arms: an [us f] step keeps the mode or sets one of the five *)
End RtBudS.
Ltac e4_us := let s := fresh "s" in let Hs := fresh "Hs" in intros s Hs; unfold E4, E4b in Hs |- *; cbv beta;
  repeat match goal with |- context [match ?e with pair _ _ => _ end] => destruct e end;
  try unfold fixedtables; cbo; first [exact Hs | reflexivity].
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.
End RtBudS.
Ltac e4_goal Hw := unfold E4, E4b in Hw |- *; cbo; first [exact Hw | reflexivity].
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

End RtBudS.
Ltac ivs E := cbn [iv_fast iv_flush_exits iv_aux iv_16 ivar_slow andb orb negb] in E; discriminate E.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

(* InflateWbFrame's kp_t, for the offset *)
End RtBudS.
Ltac kpo := first [assumption | kpo0]
with kpo0 :=
  lazymatch goal with
  | |- kp _ (abind (gs (fun s => s)) _) => apply kp_gs_id; intros ?; kpo
  | |- kp _ (abind aget _) => apply kp_aget; intros ?; kpo
  | |- kp _ (abind _ _) => apply kp_bind; [kpo | intros ?; kpo]
  | |- kp _ (if _ then _ else _) => apply kp_ifd; let E := fresh "E" in intros E; first [ivs E | kpo]
  | |- kp _ (match ?e with pair _ _ => _ end) => destruct e; kpo
  | |- kp _ (match ?e with Some _ => _ | None => _ end) => destruct e; kpo
  | |- kp _ (aret _) => apply kp_ret
  | |- kp _ aleave => apply kp_leave
  | |- kp _ (areturn _) => apply kp_return
  | |- kp _ (gr _) => apply kp_gr
  | |- kp _ (ur _) => apply kp_ur
  | |- kp _ (uc _) => apply kp_uc
  | |- kp _ (gs _) => apply kp_gs
  | |- kp _ (us _) => apply kp_us; off_us
  | |- kp _ PULLBYTE => apply kp_PULLBYTE
  | |- kp _ (NEEDBITS_k _ _) => apply kp_NEEDBITS_k
  | |- kp _ (DECODE_k _ _ _ _) => apply kp_DECODE_k
  | |- kp _ (crc_input _) => let w := fresh "w" in let Hw := fresh "Hw" in
                             intros w Hw; destruct w; unfold crc_input; cbn [rkp w_s wset_s] in Hw |- *; off_goal Hw
  | |- kp _ (amodify RESTORE) => apply kp_amodify; intros [? ? ?] ?; assumption
  | |- kp _ (fun w => _) => let w := fresh "w" in let Hw := fresh "Hw" in intros w Hw; destruct w; cbv beta;
                            cbn [w_s w_c w_r] in Hw |- *;
                            repeat match goal with |- context [match ?e with pair _ _ => _ end] =>
                                     lazymatch e with pair _ _ => fail | _ => destruct e end end;
                            cbn [rkp w_s wset_s wset_c wset_r]; first [exact Hw | off_goal Hw]
  | |- kp _ _ => progress unfold NEEDBITS, HOLD, BITS, DROPBITS, INITBITS, BYTEBITS, set_mode, set_msg, go_bad,
                  set_adler_check, CRC2, CRC4, DECODE1, DECODE2, aux, set_back, add_back, set_lens, lens_repeat; kpo
  | |- kp _ _ => progress cbv zeta; kpo
  end.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

(* the same, for the distance arms *)
End RtBudS.
Ltac kpe := first [assumption | kpe0]
with kpe0 :=
  lazymatch goal with
  | |- kp _ (abind (gs (fun s => s)) _) => apply kp_gs_id; intros ?; kpe
  | |- kp _ (abind aget _) => apply kp_aget; intros ?; kpe
  | |- kp _ (abind _ _) => apply kp_bind; [kpe | intros ?; kpe]
  | |- kp _ (if _ then _ else _) => apply kp_ifd; let E := fresh "E" in intros E; first [ivs E | kpe]
  | |- kp _ (match ?e with pair _ _ => _ end) => destruct e; kpe
  | |- kp _ (match ?e with Some _ => _ | None => _ end) => destruct e; kpe
  | |- kp _ (aret _) => apply kp_ret
  | |- kp _ aleave => apply kp_leave
  | |- kp _ (areturn _) => apply kp_return
  | |- kp _ (gr _) => apply kp_gr
  | |- kp _ (ur _) => apply kp_ur
  | |- kp _ (uc _) => apply kp_uc
  | |- kp _ (gs _) => apply kp_gs
  | |- kp _ (us _) => apply kp_us; e4_us
  | |- kp _ PULLBYTE => apply kp_PULLBYTE
  | |- kp _ (NEEDBITS_k _ _) => apply kp_NEEDBITS_k
  | |- kp _ (DECODE_k _ _ _ _) => apply kp_DECODE_k
  | |- kp _ (fun w => _) => let w := fresh "w" in let Hw := fresh "Hw" in intros w Hw; destruct w; cbv beta;
                            cbn [w_s w_c w_r] in Hw |- *;
                            repeat match goal with |- context [match ?e with pair _ _ => _ end] =>
                                     lazymatch e with pair _ _ => fail | _ => destruct e end end;
                            cbn [rkp w_s wset_s wset_c wset_r]; first [exact Hw | e4_goal Hw]
  | |- kp _ _ => progress unfold NEEDBITS, HOLD, BITS, DROPBITS, INITBITS, BYTEBITS, set_mode, set_msg, go_bad,
                  set_adler_check, CRC2, CRC4, DECODE1, DECODE2, aux, set_back, add_back, set_lens, lens_repeat; kpe
  | |- kp _ _ => progress cbv zeta; kpe
  end.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Lemma ht_setLEN : forall (P QL : inflate_state -> Prop), ht P QR4 QL (set_mode LEN).
Proof. intros P QL [s c r] _. cbn. right. reflexivity. Qed.

(* the Hoare form over the distance arms: runs end in E4 or LEN, leaves in E4 *)
End RtBudS.
Ltac ht4 := first [assumption | ht40]
with ht40 :=
  lazymatch goal with
  | |- ht _ _ _ (abind (gs (fun s => s)) _) => apply ht_gs_id; intros ?; ht4
  | |- ht _ _ _ (set_mode LEN) => apply ht_setLEN
  | |- ht _ _ _ (abind _ _) => apply ht_bind_kp; [kpe | intros ?; ht4 | intros ? ?; assumption]
  | |- ht _ _ _ (if _ then _ else _) => apply ht_ifd; let E := fresh "E" in intros E; first [ivs E | ht4]
  | |- ht _ _ _ (match ?e with pair _ _ => _ end) => destruct e; ht4
  | |- ht _ _ _ (match ?e with Some _ => _ | None => _ end) => destruct e; ht4
  | |- ht _ _ _ _ => apply ht_kp; [kpe | intros ? ?; left; assumption | intros ? ?; assumption]
  end.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

(** ** The distance arms *)

Section Dist.
  Variable fl : Z.

  Lemma ht_MATCH : ht E4 QR4 E4 (arm_MATCH ivar_slow).
  Proof. unfold arm_MATCH. ht4. Qed.

  Lemma ht_DISTEXT : ht E4 QR4 E4 (arm_DISTEXT ivar_slow).
  Proof. pose proof ht_MATCH. unfold arm_DISTEXT. ht4. Qed.

  Lemma ht_DIST : ht E4 QR4 E4 (arm_DIST ivar_slow).
  Proof. pose proof ht_DISTEXT. unfold arm_DIST. ht4. Qed.

  Lemma ht_LENEXT : ht E4 QR4 E4 (arm_LENEXT ivar_slow).
  Proof. pose proof ht_DIST. unfold arm_LENEXT. ht4. Qed.

  Lemma ht_BAD : ht E4 QR4 E4 arm_BAD.
  Proof. unfold arm_BAD. ht4. Qed.
End Dist.

(** ** LEN and the arms that fall into it *)

Section Len.
  Variables (o fl : Z).

  Lemma ht_tail_lenext : ht (OFFP o) (QRo o) (QLo o) (set_mode LENEXT ;; arm_LENEXT ivar_slow).
  Proof.
    apply (ht_bind _ E4).
    - intros [s c r] _. cbn. reflexivity.
    - intros _. apply (ht_weak E4 QR4 E4); [exact ht_LENEXT | |].
      + intros s [H|H]; [right; left; exact H | right; right; exact H].
      + intros s H. right. exact H.
  Qed.

  Ltac hto := first [assumption | hto0]
  with hto0 :=
    lazymatch goal with
    | |- ht _ _ _ (abind (gs (fun s => s)) _) => apply ht_gs_id; intros ?; hto
    | |- ht _ _ _ (abind (set_mode LENEXT) (fun _ => arm_LENEXT _)) => exact ht_tail_lenext
    | |- ht _ _ _ (abind _ _) => apply ht_bind_kp; [kpo | intros ?; hto | intros ? ?; left; assumption]
    | |- ht _ _ _ (if _ then _ else _) => apply ht_ifd; let E := fresh "E" in intros E; first [ivs E | hto]
    | |- ht _ _ _ (match ?e with pair _ _ => _ end) => destruct e; hto
    | |- ht _ _ _ (match ?e with Some _ => _ | None => _ end) => destruct e; hto
    | |- ht _ _ _ _ => apply ht_kp; [kpo | intros ? ?; left; assumption | intros ? ?; left; assumption]
    end.

  Lemma kpo_lenlens_while1 : forall k, kp (OFFP o) (lenlens_while1 k).
  Proof. induction k as [|k IH]; cbn [lenlens_while1]; kpo. Qed.
  Lemma kpo_lenlens_while2 : forall k, kp (OFFP o) (lenlens_while2 k).
  Proof. induction k as [|k IH]; cbn [lenlens_while2]; kpo. Qed.
  Lemma kpo_codelens_body : kp (OFFP o) codelens_body.
  Proof. unfold codelens_body. kpo. Qed.
  Lemma kpo_codelens_while : forall k, kp (OFFP o) (codelens_while k).
  Proof. pose proof kpo_codelens_body. induction k as [|k IH]; cbn [codelens_while]; kpo. Qed.

  Lemma ht_LEN : ht (OFFP o) (QRo o) (QLo o) (arm_LEN ivar_slow).
  Proof. unfold arm_LEN. hto. Qed.

  Lemma ht_LEN_ : ht (OFFP o) (QRo o) (QLo o) (arm_LEN_ ivar_slow).
  Proof. pose proof ht_LEN. unfold arm_LEN_. hto. Qed.

  Lemma ht_CODELENS : ht (OFFP o) (QRo o) (QLo o) (arm_CODELENS ivar_slow fl).
  Proof. pose proof ht_LEN_. pose proof (kpo_codelens_while 321). unfold arm_CODELENS. hto. Qed.

  Lemma ht_LENLENS : ht (OFFP o) (QRo o) (QLo o) (arm_LENLENS ivar_slow fl).
  Proof.
    pose proof ht_CODELENS. pose proof (kpo_lenlens_while1 19). pose proof (kpo_lenlens_while2 19).
    unfold arm_LENLENS. hto.
  Qed.

  Lemma ht_TABLE : ht (OFFP o) (QRo o) (QLo o) (arm_TABLE ivar_slow fl).
  Proof. pose proof ht_LENLENS. unfold arm_TABLE. hto. Qed.
End Len.

(** ** The arms that write no offset *)

Section Clean.
  Variables (o fl : Z).

  Lemma kpo_HCRC : kp (OFFP o) arm_HCRC.
  Proof. unfold arm_HCRC. kpo. Qed.
  Lemma kpo_COMMENT : kp (OFFP o) arm_COMMENT.
  Proof. pose proof kpo_HCRC. unfold arm_COMMENT, name_like. kpo. Qed.
  Lemma kpo_NAME : kp (OFFP o) arm_NAME.
  Proof. pose proof kpo_COMMENT. unfold arm_NAME, name_like. kpo. Qed.
  Lemma kpo_EXTRA : kp (OFFP o) arm_EXTRA.
  Proof. pose proof kpo_NAME. unfold arm_EXTRA. kpo. Qed.
  Lemma kpo_EXLEN : kp (OFFP o) arm_EXLEN.
  Proof. pose proof kpo_EXTRA. unfold arm_EXLEN. kpo. Qed.
  Lemma kpo_OS : kp (OFFP o) arm_OS.
  Proof. pose proof kpo_EXLEN. unfold arm_OS. kpo. Qed.
  Lemma kpo_TIME : kp (OFFP o) arm_TIME.
  Proof. pose proof kpo_OS. unfold arm_TIME. kpo. Qed.
  Lemma kpo_FLAGS : kp (OFFP o) arm_FLAGS.
  Proof. pose proof kpo_TIME. unfold arm_FLAGS. kpo. Qed.
  Lemma kpo_HEAD : kp (OFFP o) (arm_HEAD ivar_slow).
  Proof. unfold arm_HEAD. kpo. Qed.
  Lemma kpo_TYPEDO : kp (OFFP o) (arm_TYPEDO ivar_slow fl).
  Proof. unfold arm_TYPEDO. kpo. Qed.
  Lemma kpo_TYPE : kp (OFFP o) (arm_TYPE ivar_slow fl).
  Proof. pose proof kpo_TYPEDO. unfold arm_TYPE. kpo. Qed.
  Lemma kpo_DICT : kp (OFFP o) (arm_DICT ivar_slow fl).
  Proof. pose proof kpo_TYPE. unfold arm_DICT. kpo. Qed.
  Lemma kpo_DICTID : kp (OFFP o) (arm_DICTID ivar_slow fl).
  Proof. pose proof kpo_DICT. unfold arm_DICTID. kpo. Qed.
  Lemma kpo_COPY : kp (OFFP o) arm_COPY.
  Proof. unfold arm_COPY. kpo. Qed.
  Lemma kpo_COPY_ : kp (OFFP o) arm_COPY_.
  Proof. pose proof kpo_COPY. unfold arm_COPY_. kpo. Qed.
  Lemma kpo_STORED : kp (OFFP o) (arm_STORED ivar_slow fl).
  Proof. pose proof kpo_COPY_. unfold arm_STORED. kpo. Qed.
  Lemma kpo_LIT : kp (OFFP o) arm_LIT.
  Proof. unfold arm_LIT. kpo. Qed.
  Lemma kpo_DONE : kp (OFFP o) arm_DONE.
  Proof. unfold arm_DONE. kpo. Qed.
  Lemma kpo_LENGTH : kp (OFFP o) arm_LENGTH.
  Proof. pose proof kpo_DONE. unfold arm_LENGTH. kpo. Qed.
  Lemma kpo_CHECK : kp (OFFP o) arm_CHECK.
  Proof. pose proof kpo_LENGTH. unfold arm_CHECK. kpo. Qed.
  Lemma kpo_MEM : kp (OFFP o) arm_MEM.
  Proof. unfold arm_MEM. kpo. Qed.
  Lemma kpo_SYNC : kp (OFFP o) arm_SYNC.
  Proof. unfold arm_SYNC. kpo. Qed.
End Clean.

(** ** One trip *)

Lemma rk2_kp : forall {A} o (m : AM A) w, kp (OFFP o) m -> is_offset (w_s w) = o -> rk2 (QRo o) (QLo o) (m w).
Proof.
  intros A o m w H Hw. exact (ht_kp _ _ _ m H (fun s Hs => or_introl Hs) (fun s Hs => or_introl Hs) w Hw).
Qed.

Lemma rk2_e4 : forall {A} o (m : AM A) w, ht E4 QR4 E4 m -> E4 (w_s w) -> rk2 (QRo o) (QLo o) (m w).
Proof.
  intros A o m w H Hw. pose proof (H w Hw) as X. destruct (m w); cbn [rk2] in *;
    [destruct X as [X|X]; [right; left; exact X | right; right; exact X] | right; exact X | right; exact X].
Qed.

End RtBudS.
Ltac arm_case o fl w Hw E :=
  first
  [ exact (rk2_kp o _ w (kpo_HEAD o) Hw) | exact (rk2_kp o _ w (kpo_FLAGS o) Hw)
  | exact (rk2_kp o _ w (kpo_TIME o) Hw) | exact (rk2_kp o _ w (kpo_OS o) Hw)
  | exact (rk2_kp o _ w (kpo_EXLEN o) Hw) | exact (rk2_kp o _ w (kpo_EXTRA o) Hw)
  | exact (rk2_kp o _ w (kpo_NAME o) Hw) | exact (rk2_kp o _ w (kpo_COMMENT o) Hw)
  | exact (rk2_kp o _ w (kpo_HCRC o) Hw) | exact (rk2_kp o _ w (kpo_DICTID o fl) Hw)
  | exact (rk2_kp o _ w (kpo_DICT o fl) Hw) | exact (rk2_kp o _ w (kpo_TYPE o fl) Hw)
  | exact (rk2_kp o _ w (kpo_TYPEDO o fl) Hw) | exact (rk2_kp o _ w (kpo_STORED o fl) Hw)
  | exact (rk2_kp o _ w (kpo_COPY_ o) Hw) | exact (rk2_kp o _ w (kpo_COPY o) Hw)
  | exact (rk2_kp o _ w (kpo_LIT o) Hw) | exact (rk2_kp o _ w (kpo_CHECK o) Hw)
  | exact (rk2_kp o _ w (kpo_LENGTH o) Hw) | exact (rk2_kp o _ w (kpo_DONE o) Hw)
  | exact (rk2_kp o _ w (kpo_MEM o) Hw) | exact (rk2_kp o _ w (kpo_SYNC o) Hw)
  | exact (ht_LEN o w Hw) | exact (ht_LEN_ o w Hw) | exact (ht_CODELENS o fl w Hw)
  | exact (ht_LENLENS o fl w Hw) | exact (ht_TABLE o fl w Hw)
  | (apply (rk2_e4 o); [ first [exact ht_MATCH | exact ht_DISTEXT | exact ht_DIST | exact ht_LENEXT | exact ht_BAD]
                       | unfold E4, E4b; rewrite E; reflexivity ]) ].
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

(** A trip keeps the offset, or runs into the distance arms (and on to LEN), or leaves inside them. *)
Theorem trip_off : forall fl o w, is_offset (w_s w) = o -> rk2 (QRo o) (QLo o) (dispatch ivar_slow fl w).
Proof.
  intros fl o w Hw.
  unfold dispatch, abind, gs. cbv beta iota zeta.
  repeat match goal with
  | |- rk2 _ _ ((if is_mode (w_s w) =? ?X then _ else _) w) =>
      let E := fresh "E" in destruct (Z.eqb_spec (is_mode (w_s w)) X) as [E|E]; [arm_case o fl w Hw E|]
  end.
  arm_case o fl w Hw tt.
Qed.

(** A LIT trip keeps the offset. *)
Theorem lit_off : forall fl o w, is_mode (w_s w) = LIT -> is_offset (w_s w) = o ->
  rk2 (OFFP o) (OFFP o) (dispatch ivar_slow fl w).
Proof.
  intros fl o w Hm Hw.
  assert (D : dispatch ivar_slow fl w = arm_LIT w) by (rewrite (ZDisp.dispatch_sel fl w), Hm; reflexivity).
  rewrite D. exact (ht_kp _ _ _ _ (kpo_LIT o) (fun s H => H) (fun s H => H) w Hw).
Qed.

(** A trip from a distance arm runs into the distance arms or to LEN, and leaves inside them. *)
Theorem trip_e4 : forall fl w, E4 (w_s w) -> rk2 QR4 E4 (dispatch ivar_slow fl w).
Proof.
  intros fl w H4.
  unfold dispatch, abind, gs. cbv beta iota zeta.
  repeat match goal with
  | |- rk2 _ _ ((if is_mode (w_s w) =? ?X then _ else _) w) =>
      let E := fresh "E" in destruct (Z.eqb_spec (is_mode (w_s w)) X) as [E|E];
      [first [ exact (ht_MATCH w H4) | exact (ht_DISTEXT w H4) | exact (ht_DIST w H4) | exact (ht_LENEXT w H4)
             | exact (ht_BAD w H4) | (exfalso; unfold E4, E4b in H4; rewrite E in H4; discriminate H4) ]|]
  end.
  exfalso. unfold E4, E4b in H4.
  repeat match goal with E : is_mode (w_s w) <> ?X |- _ =>
    apply Z.eqb_neq in E; rewrite E in H4; clear E end.
  discriminate H4.
Qed.

End RtBudS.
