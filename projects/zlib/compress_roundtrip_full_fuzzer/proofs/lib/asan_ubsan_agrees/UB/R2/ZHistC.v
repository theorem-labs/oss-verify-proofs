(* U twin of             (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(** * R2.ZHistC — layer 2: the bit-buffer primitives and the [lockh] tactic (pc-inflate,           ; Z1's S2)

    All at the trivial condition [T3]; the arms that need one (set_adler_check: the header, where call k wrote
    nothing; CHECK / LENGTH: the phase switch) are done by hand. *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateFast.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateFastU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateArms.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZSem.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZMore.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZMono.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHist.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHistA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHistB.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope am_scope.

Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Definition T3 : Z -> Z -> iw -> Prop := fun _ _ _ => True.

Lemma LockH_bindT : forall {A B} (m : AM A) (f : A -> AM B), LockH T3 m -> (forall x, LockH T3 (f x)) ->
  LockH T3 (abind m f).
Proof. intros A B m f H1 H2. apply LockH_bind; [exact H1 | intros; exact I | exact H2]. Qed.

Lemma hb_initbits : hb_upd (fun r => irset_bits (irset_hold r 0) 0).
Proof.
  split.
  - intros r. cbn. repeat split.
  - intros r r' Hh Hb Hr. cbn [ir_hold ir_bits ir_ret irset_bits irset_hold]. rewrite Hr. auto.
Qed.

Lemma hb_bytebits : hb_upd (fun r => let k := Z.land (ir_bits r) 7 in
                                     irset_bits (irset_hold r (Z.shiftr (ir_hold r) k)) (wrap32 (ir_bits r - k))).
Proof.
  split.
  - intros r. cbn. repeat split.
  - intros r r' Hh Hb Hr. cbv zeta. cbn [ir_hold ir_bits ir_ret irset_bits irset_hold]. rewrite Hh, Hb, Hr. auto.
Qed.

Lemma hb_set_ret : forall v, hb_upd (fun r => irset_ret r v).
Proof.
  intros v. split.
  - intros r. cbn. repeat split.
  - intros r r' Hh Hb Hr. cbn [ir_hold ir_bits ir_ret irset_ret]. rewrite Hh, Hb. auto.
Qed.

Lemma LockH_DROPBITS : forall n, LockH T3 (DROPBITS n).
Proof. intros n. unfold DROPBITS. apply LockH_ur_hb, hb_dropbits. Qed.
Lemma LockH_INITBITS : LockH T3 INITBITS.
Proof. unfold INITBITS. apply LockH_ur_hb, hb_initbits. Qed.
Lemma LockH_BYTEBITS : LockH T3 BYTEBITS.
Proof. unfold BYTEBITS. apply LockH_ur_hb, hb_bytebits. Qed.
Lemma LockH_set_ret : forall v, LockH T3 (ur (fun r => irset_ret r v)).
Proof. intros v. apply LockH_ur_hb, hb_set_ret. Qed.

Lemma LockH_BITS : forall n, LockH T3 (BITS n).
Proof. intros n. unfold BITS. apply LockH_gr_hb. intros r r' Hh Hb. rewrite Hh. reflexivity. Qed.
Lemma LockH_HOLD : LockH T3 HOLD.
Proof. unfold HOLD. apply LockH_gr_hb. intros r r' Hh Hb. exact Hh. Qed.
Lemma LockH_bits : LockH T3 (gr ir_bits).
Proof. apply LockH_gr_hb. intros r r' Hh Hb. exact Hb. Qed.

Lemma LockH_NEEDBITS_k : forall k n, LockH T3 (NEEDBITS_k k n).
Proof.
  induction k as [|k IH]; intros n; cbn [NEEDBITS_k]; [apply LockH_ret|].
  apply LockH_bindT; [apply LockH_bits | intros b0]. apply LockH_if; [|apply LockH_ret].
  apply LockH_bindT; [apply LockH_PULLBYTE | intros _; apply IH].
Qed.

Lemma LockH_NEEDBITS : forall n, LockH T3 (NEEDBITS n).
Proof. intros n. apply LockH_NEEDBITS_k. Qed.

Lemma LockH_DECODE_k : forall k p index need, LockH T3 (DECODE_k k p index need).
Proof.
  induction k as [|k IH]; intros p index need; cbn [DECODE_k].
  - apply LockH_bindT; [apply LockH_HOLD | intros h]. apply LockH_gs. intros s T. reflexivity.
  - apply LockH_bindT; [apply LockH_HOLD | intros h]. apply LockH_bindT; [apply LockH_bits | intros b0].
    apply LockH_bindT; [apply LockH_gs; intros s T; reflexivity | intros e]. apply LockH_if; [apply LockH_ret|].
    apply LockH_bindT; [apply LockH_PULLBYTE | intros _; apply IH].
Qed.

Lemma LockH_DECODE1 : forall p nbits, LockH T3 (DECODE1 p nbits).
Proof. intros p nbits. apply LockH_DECODE_k. Qed.
Lemma LockH_DECODE2 : forall p last, LockH T3 (DECODE2 p last).
Proof. intros p last. apply LockH_DECODE_k. Qed.

Lemma LockH_set_msg : forall m, LockH T3 (set_msg m).
Proof.
  intros m a b y u R _. unfold set_msg, uc. split; [|split].
  2: { intros rc y1 E. discriminate E. }
  2: { intros y1 E. discriminate E. }
  intros x y1 E. injection E as <- <-. eexists. split; [reflexivity|].
  destruct R as [Rs Rnx Rhv Rpt Rlf Rhd Rbt Rin Rou Rrt Rip Rob Rol Rms Rwh Rwi Rck Rtt Rto Ra Rb Rnh].
  constructor; cbn [w_s w_c w_r wset_c ic_input ic_outbuf ic_msg ic_total_out icset_msg]; try assumption; reflexivity.
Qed.

End RtBudS.
Ltac usok_tac :=
  repeat split; intros; first [reflexivity | match goal with s : inflate_state |- _ => destruct s; reflexivity end].
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Lemma LockH_set_mode : forall m, LockH T3 (set_mode m).
Proof. intros m. unfold set_mode. apply LockH_us. usok_tac. Qed.

Lemma LockH_go_bad : forall m, LockH T3 (go_bad m).
Proof. intros m. unfold go_bad. apply LockH_bindT; [apply LockH_set_msg | intros _; apply LockH_set_mode]. Qed.

End RtBudS.
Ltac lockh_step :=
  match goal with
  | |- LockH T3 (NEEDBITS _) => apply LockH_NEEDBITS
  | |- LockH T3 (BITS _) => apply LockH_BITS
  | |- LockH T3 (DROPBITS _) => apply LockH_DROPBITS
  | |- LockH T3 INITBITS => apply LockH_INITBITS
  | |- LockH T3 BYTEBITS => apply LockH_BYTEBITS
  | |- LockH T3 HOLD => apply LockH_HOLD
  | |- LockH T3 (gr ir_bits) => apply LockH_bits
  | |- LockH T3 PULLBYTE => apply LockH_PULLBYTE
  | |- LockH T3 (DECODE1 _ _) => apply LockH_DECODE1
  | |- LockH T3 (DECODE2 _ _) => apply LockH_DECODE2
  | |- LockH T3 (set_mode _) => apply LockH_set_mode
  | |- LockH T3 (set_msg _) => apply LockH_set_msg
  | |- LockH T3 (go_bad _) => apply LockH_go_bad
  | |- LockH T3 (ur (fun r => irset_ret r _)) => apply LockH_set_ret
  | |- LockH T3 (aret _) => apply LockH_ret
  | |- LockH T3 aleave => apply LockH_leave
  | |- LockH T3 (areturn _) => apply LockH_return
  | |- LockH T3 (abind (gs (fun s => s)) _) => apply LockH_gs_dep; [intros ? ?; reflexivity | intros ?]
  | |- LockH T3 (gs _) => apply LockH_gs; intros ? ?; reflexivity
  | |- LockH T3 (us _) => apply LockH_us; usok_tac
  | |- LockH T3 (if _ then _ else _) => apply LockH_if
  | |- LockH T3 (match ?x with pair _ _ => _ end) => destruct x
  | |- LockH T3 (match ?x with Some _ => _ | None => _ end) => destruct x
  | |- LockH T3 (abind _ _) => apply LockH_bindT; [| intros ?]
  | |- LockH T3 (aux _ _) => unfold aux
  | |- LockH T3 (set_back _ _) => unfold set_back
  | |- LockH T3 (add_back _ _) => unfold add_back
  | |- LockH T3 (let _ := _ in _) => cbv zeta
  end.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.
End RtBudS.
Ltac lockh := repeat lockh_step.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

(** A first arm by the tactic alone. *)
Lemma LockH_TYPEDO : forall iv fl, LockH T3 (arm_TYPEDO iv fl).
Proof. intros iv fl. unfold arm_TYPEDO. lockh. Qed.

End RtBudS.
