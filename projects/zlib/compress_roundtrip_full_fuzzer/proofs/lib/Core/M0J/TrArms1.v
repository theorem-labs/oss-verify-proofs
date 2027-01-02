(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*                copy of               md5                                 , module paths moved (                      ) *)
(* unit-d           , M0 inflate / route (A) phase (b): the inflate arms of the two models commute with the
   translation, arm by arm, by walking the two arm texts in lockstep (tactic [amr]). This file: the variant record, the
   lockstep tactic, and the arms that call neither inflate_fast nor inflate_table nor the adler update. *)

From Stdlib Require Import ZArith List Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.M0J.Tr Core.M0J.TrAM Core.M0J.TrCk
  Core.M0J.TrLoop Core.M0J.TrArms0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Z.InflateArms
  ubsan_halts.ZlibSpec.zmodel.InflateArms.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Z.InflateFast
  ubsan_halts.ZlibSpec.zmodel.InflateFast.
Open Scope Z_scope.
Local Opaque ubsan_halts.Z.InflateState.icrc32_upd ubsan_halts.ZlibSpec.zmodel.InflateState.icrc32_upd
  ubsan_halts.Z.ZChecksum.crc32_model ubsan_halts.ZlibSpec.zmodel.ZChecksum.crc32_model
  ubsan_halts.Z.ZChecksum.adler32_model ubsan_halts.ZlibSpec.zmodel.ZChecksum.adler32_model.

(** the variant: spec/zmodel's has iv_16 (off for every Z/ variant) *)
Definition trIV (iv : ubsan_halts.Z.InflateState.ivariant) : ubsan_halts.ZlibSpec.zmodel.InflateState.ivariant :=
  ubsan_halts.ZlibSpec.zmodel.InflateState.mkIV (ubsan_halts.Z.InflateState.iv_fast iv)
    (ubsan_halts.Z.InflateState.iv_flush_exits iv) (ubsan_halts.Z.InflateState.iv_aux iv) (trLay
    (ubsan_halts.Z.InflateState.iv_lay iv)) false.
Lemma tr_iv_fast : forall iv, ubsan_halts.ZlibSpec.zmodel.InflateState.iv_fast (trIV iv) =
  ubsan_halts.Z.InflateState.iv_fast iv. Proof. reflexivity. Qed.
Lemma tr_iv_flush_exits : forall iv, ubsan_halts.ZlibSpec.zmodel.InflateState.iv_flush_exits (trIV iv) =
  ubsan_halts.Z.InflateState.iv_flush_exits iv. Proof. reflexivity. Qed.
Lemma tr_iv_aux : forall iv, ubsan_halts.ZlibSpec.zmodel.InflateState.iv_aux (trIV iv) =
  ubsan_halts.Z.InflateState.iv_aux iv. Proof. reflexivity. Qed.
Lemma tr_iv_16 : forall iv, ubsan_halts.ZlibSpec.zmodel.InflateState.iv_16 (trIV iv) = false. Proof. reflexivity. Qed.
Lemma tr_ivar_ref : trIV ubsan_halts.Z.InflateState.ivar_ref = ubsan_halts.ZlibSpec.zmodel.InflateState.ivar_ref. Proof.
  reflexivity. Qed.
#[global] Hint Rewrite tr_iv_fast tr_iv_flush_exits tr_iv_aux tr_iv_16 : tr.

Definition trFP (f : ubsan_halts.Z.InflateFast.fromptr) : ubsan_halts.ZlibSpec.zmodel.InflateFast.fromptr := match f
  with ubsan_halts.Z.InflateFast.FWin i => ubsan_halts.ZlibSpec.zmodel.InflateFast.FWin i |
  ubsan_halts.Z.InflateFast.FOut i => ubsan_halts.ZlibSpec.zmodel.InflateFast.FOut i end.
#[global] Instance TrC_FP : TrC ubsan_halts.Z.InflateFast.fromptr ubsan_halts.ZlibSpec.zmodel.InflateFast.fromptr :=
  trFP.
#[global] Instance TrC_pair {A A' B B'} `{TrC A A'} `{TrC B B'} : TrC (A * B) (A' * B') := fun p => (tr (fst p), tr (snd p)).
#[global] Instance TrC_opt {A A'} `{TrC A A'} : TrC (option A) (option A') := fun o => option_map tr o.

Ltac trv := cbv beta delta [tr TrC_Z TrC_unit TrC_bool TrC_IS TrC_IC TrC_IR TrC_W TrC_CP TrC_FP TrC_pair TrC_opt].
Ltac lf := intros; trv; cbv beta; autorewrite with tr trf; reflexivity.

Ltac head_of t := lazymatch t with ?f _ => head_of f | _ => t end.

(* the arm lemmas proved so far, tried before unfolding *)
Ltac amr_known := fail.

Ltac amr :=
  lazymatch goal with
  | |- AMR _ (ubsan_halts.Z.InflateState.abind _ _) (ubsan_halts.ZlibSpec.zmodel.InflateState.abind _ _) =>
      refine (AMR_bind tr _ _ _ _ _ _ _); [ amr | let a := fresh "a" in intro a; trv; cbv beta; amr ]
  | |- AMR _ (ubsan_halts.Z.InflateState.aret _) (ubsan_halts.ZlibSpec.zmodel.InflateState.aret _) => apply AMR_ret; lf
  | |- AMR _ (if _ then _ else _) (if _ then _ else _) => apply AMR_if; [ lf | amr | amr ]
  | |- AMR _ ubsan_halts.Z.InflateState.aleave ubsan_halts.ZlibSpec.zmodel.InflateState.aleave => apply AMR_leave
  | |- AMR _ (ubsan_halts.Z.InflateState.areturn _) (ubsan_halts.ZlibSpec.zmodel.InflateState.areturn _) => apply
    AMR_return; lf
  | |- AMR _ ubsan_halts.Z.InflateState.aget ubsan_halts.ZlibSpec.zmodel.InflateState.aget => exact AMR_get
  | |- AMR _ (ubsan_halts.Z.InflateState.gs _) (ubsan_halts.ZlibSpec.zmodel.InflateState.gs _) => apply AMR_gs; lf
  | |- AMR _ (ubsan_halts.Z.InflateState.gc _) (ubsan_halts.ZlibSpec.zmodel.InflateState.gc _) => apply AMR_gc; lf
  | |- AMR _ (ubsan_halts.Z.InflateState.gr _) (ubsan_halts.ZlibSpec.zmodel.InflateState.gr _) => apply AMR_gr; lf
  | |- AMR _ (ubsan_halts.Z.InflateState.us _) (ubsan_halts.ZlibSpec.zmodel.InflateState.us _) => apply AMR_us; lf
  | |- AMR _ (ubsan_halts.Z.InflateState.uc _) (ubsan_halts.ZlibSpec.zmodel.InflateState.uc _) => apply AMR_uc; lf
  | |- AMR _ (ubsan_halts.Z.InflateState.ur _) (ubsan_halts.ZlibSpec.zmodel.InflateState.ur _) => apply AMR_ur; lf
  | |- AMR _ (ubsan_halts.Z.InflateState.amodify _) (ubsan_halts.ZlibSpec.zmodel.InflateState.amodify _) => apply
    AMR_modify; lf
  | |- AMR _ (ubsan_halts.Z.InflateState.agets _) (ubsan_halts.ZlibSpec.zmodel.InflateState.agets _) => apply AMR_gets;
    lf
  | |- AMR _ (match ?x with _ => _ end) _ =>
      destruct x; cbv beta iota zeta delta [option_map fst snd trFP]; amr
  | |- AMR _ ?m ?m' =>
      first [ solve [ amr_known ]
            | let h := head_of m in let h' := head_of m' in unfold h, h'; cbv beta zeta; amr ]
  end.

Local Notation idu := (fun x : unit => x).

Lemma tr_aux : forall iv f f', (forall s, trIS (f s) = f' (trIS s)) -> AMR idu (ubsan_halts.Z.InflateArms.aux iv f)
  (ubsan_halts.ZlibSpec.zmodel.InflateArms.aux (trIV iv) f').
Proof. intros iv f f' E. unfold ubsan_halts.Z.InflateArms.aux, ubsan_halts.ZlibSpec.zmodel.InflateArms.aux. apply
  AMR_if; [lf| apply AMR_us; exact E| apply AMR_ret; reflexivity]. Qed.

Lemma tr_set_back : forall iv v, AMR idu (ubsan_halts.Z.InflateArms.set_back iv v)
  (ubsan_halts.ZlibSpec.zmodel.InflateArms.set_back (trIV iv) v).
Proof. intros iv v. apply tr_aux. lf. Qed.

Lemma tr_add_back : forall iv v, AMR idu (ubsan_halts.Z.InflateArms.add_back iv v)
  (ubsan_halts.ZlibSpec.zmodel.InflateArms.add_back (trIV iv) v).
Proof. intros iv v. apply tr_aux. lf. Qed.

Lemma tr_RESTORE : forall w, trW (ubsan_halts.Z.InflateState.RESTORE w) =
  ubsan_halts.ZlibSpec.zmodel.InflateState.RESTORE (trW w).
Proof. intros [s c r]. reflexivity. Qed.
Lemma tr_LOAD : forall w, trW (ubsan_halts.Z.InflateState.LOAD w) = ubsan_halts.ZlibSpec.zmodel.InflateState.LOAD (trW
  w).
Proof. intros [s c r]. reflexivity. Qed.
#[global] Hint Rewrite tr_RESTORE tr_LOAD : tr.

Ltac amr_known ::= first [ exact tr_PULLBYTE | apply tr_NEEDBITS | apply tr_NEEDBITS_k | apply tr_BITS | exact tr_HOLD
  | apply tr_DROPBITS | exact tr_INITBITS | exact tr_BYTEBITS | apply tr_set_mode | apply tr_set_msg | apply tr_go_bad
  | apply tr_set_adler_check | apply tr_CRC2 | apply tr_CRC4 | apply tr_crc_input | apply tr_set_back | apply tr_add_back ].

Lemma tr_arm_DONE : AMR idu ubsan_halts.Z.InflateArms.arm_DONE ubsan_halts.ZlibSpec.zmodel.InflateArms.arm_DONE.
Proof. amr. Qed.

Lemma tr_arm_BAD : AMR idu ubsan_halts.Z.InflateArms.arm_BAD ubsan_halts.ZlibSpec.zmodel.InflateArms.arm_BAD.
Proof. amr. Qed.

Lemma tr_arm_MEM : AMR idu ubsan_halts.Z.InflateArms.arm_MEM ubsan_halts.ZlibSpec.zmodel.InflateArms.arm_MEM.
Proof. amr. Qed.

Lemma tr_arm_SYNC : AMR idu ubsan_halts.Z.InflateArms.arm_SYNC ubsan_halts.ZlibSpec.zmodel.InflateArms.arm_SYNC.
Proof. amr. Qed.

Lemma tr_arm_LENGTH : AMR idu ubsan_halts.Z.InflateArms.arm_LENGTH ubsan_halts.ZlibSpec.zmodel.InflateArms.arm_LENGTH.
Proof. amr. Qed.

Lemma tr_arm_LIT : AMR idu ubsan_halts.Z.InflateArms.arm_LIT ubsan_halts.ZlibSpec.zmodel.InflateArms.arm_LIT.
Proof. amr. Qed.

Lemma tr_arm_COPY : AMR idu ubsan_halts.Z.InflateArms.arm_COPY ubsan_halts.ZlibSpec.zmodel.InflateArms.arm_COPY.
Proof. amr. Qed.
